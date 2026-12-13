"""Exercise the command-line verifier on small, self-contained databases."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


VERIFIER = Path(__file__).resolve().parents[1] / 'mmverify.py'


class VerifierTest(unittest.TestCase):
    def run_verifier(self, source, *options, files=None):
        # Isolate relative $[ ... $] paths and run the same entry point as users.
        with tempfile.TemporaryDirectory() as directory:
            for name, content in (files or {}).items():
                (Path(directory) / name).write_text(content, encoding='ascii')
            return subprocess.run(
                [sys.executable, str(VERIFIER), *options],
                input=source, text=True, capture_output=True,
                cwd=directory, timeout=10)

    def assertVerifies(self, source, **kwargs):
        result = self.run_verifier(source, '-v', '3', **kwargs)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('Correct proof!', result.stderr)

    def assertRejects(self, source, reason='', *options):
        result = self.run_verifier(source, *options)
        self.assertNotEqual(result.returncode, 0, source)
        # A Python crash or a missing input file must not count as rejection.
        diagnostic = result.stderr.strip().rpartition('\n')[-1]
        self.assertRegex(diagnostic, r'^(?:__main__\.)?MM(?:Key)?Error: ', result.stderr)
        self.assertIn(reason, diagnostic)


class ProofTests(VerifierTest):
    def test_substitution_in_both_formats(self):
        rules = '$c t A $. $v x $. fx $f t x $. a $a t A $. dup $a t x x $.'
        for proof in ('a dup', '( a dup ) AB'):
            with self.subTest(proof=proof):
                self.assertVerifies(rules + ' th $p t A A $= ' + proof + ' $.')

    def test_essential_hypothesis_is_checked_after_substitution(self):
        rules = """
            $c t u A B $. $v x $. fx $f t x $.
            a $a t A $. b $a u B $. good $a u A $.
            ${ h $e u x $. use $a t x $. $}
        """
        self.assertVerifies(rules + ' th $p t A $= a good use $.')
        self.assertRejects(rules + ' th $p t A $= a b use $.', 'essential hypothesis')

    def test_stack_errors(self):
        rules = '$c t u $. a $a t $. b $a u $. ${ h $e t $. use $a t $. $}'
        for proof, reason in [('use', 'underflow'), ('a a', 'more than one'),
                              ('b', 'does not match'), ('missing', 'missing')]:
            with self.subTest(proof=proof):
                self.assertRejects(rules + ' th $p t $= ' + proof + ' $.', reason)

    def test_wrong_floating_type(self):
        self.assertRejects('$c t u $. $v x $. fx $f t x $. a $a u $. '
                           'id $a t x $. th $p t $= a id $.', 'floating')

    def test_disjoint_substitutions(self):
        rules = """
            $c t $. $v x y $. fx $f t x $. fy $f t y $.
            ${ $d x y $. pair $a t x y $. $}
        """
        proof = ' th $p t x y $= fx fy pair $.'
        self.assertVerifies(rules + ' $d y x $.' + proof)
        self.assertRejects(rules + proof, 'Disjoint')
        self.assertRejects(rules + ' $d x y $. th $p t x x $= fx fx pair $.',
                           'Disjoint')

    def test_hypothesis_expires_but_assertion_survives(self):
        rules = '$c t $. a $a t $. ${ h $e t $. copy $p t $= h $. $}'
        self.assertVerifies(rules + ' th $p t $= a copy $.')
        self.assertRejects(rules + ' th $p t $= h $.', 'hypothesis')

    def test_float_can_be_redeclared_without_reviving_old_label(self):
        rules = '$c t $. $v x $. ${ old $f t x $. $} new $f t x $.'
        self.assertVerifies(rules + ' th $p t x $= new $.')
        self.assertRejects(rules + ' th $p t x $= old $.', 'hypothesis')


class CompressedProofTests(VerifierTest):
    def test_save_and_recall(self):
        rules = '$c t $. a $a t $. ${ l $e t $. r $e t $. join $a t $. $}'
        self.assertVerifies(rules + ' th $p t $= ( a join ) AZCB $.')

    def test_recalled_step_still_has_to_match(self):
        rules = '$c t u $. a $a t $. ${ l $e t $. r $e u $. join $a t $. $}'
        self.assertRejects(rules + ' th $p t $= ( a join ) AZCB $.',
                           'essential hypothesis')

    def test_reference_before_save(self):
        self.assertRejects('$c t $. a $a t $. th $p t $= ( a ) B $.', 'saved')

    def test_multi_digit_index_across_whitespace(self):
        # UA is 21. Only the last label proves t.
        names = ['a' + str(i) for i in range(20)]
        rules = '$c t u $. ' + ' '.join(name + ' $a u $.' for name in names)
        table = ' '.join(names + ['last'])
        self.assertVerifies(rules + ' last $a t $. th $p t $= ( ' + table + ' ) U A $.')

    def test_optional_floating_hypothesis(self):
        # x is used by the proof but is absent from the theorem's frame.
        self.assertVerifies('$c t $. $v x $. fx $f t x $. '
                            '${ h $e t x $. drop $a t $. $} '
                            'th $p t $= ( fx drop ) AAB $.')


class ReaderTests(VerifierTest):
    def test_include_once_and_resume_same_line(self):
        self.assertVerifies('$[ a.mm $] $[ ./a.mm $] th $p t $= ax $.',
                            files={'a.mm': '$c t $. ax $a t $.'})

    def test_ignore_inclusion_in_comment(self):
        self.assertVerifies('$( $[ missing.mm $] $) $c t $. a $a t $. th $p t $= a $.')

    def test_malformed_comments_and_includes(self):
        for source in ('$( unclosed', '$( $( nested $) $)', '$)', '$[ a.mm $.'):
            with self.subTest(source=source):
                self.assertRejects(source)

    def test_invalid_declarations(self):
        for source in ('$c t t $.', '$c t $v $.', '$c t $. $v t $.',
                       '$c t $. $v x $. bad $a t x $.',
                       '$c t $. $v x $. f $f t x $. ${ g $f t x $. $}',
                       '$c t $. a $a t $. a $a t $.', '$c t $. bad! $a t $.',
                       '$c t $. $a t $.', '$c t $. a $a unknown $.', '$q'):
            with self.subTest(source=source):
                self.assertRejects(source)

    def test_unclosed_scope(self):
        self.assertRejects('$c t $. ${ a $a t $.')


class CommandLineTests(VerifierTest):
    def test_file_and_label_range(self):
        source = """
            $c t $. a $a t $. before $p t $= missing $.
            target $p t $= a $. after $p t $= missing $.
        """
        result = self.run_verifier('', '-v', '3', '-b', 'target', '-s', 'after',
                                   'db.mm', files={'db.mm': source})
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr.count('Correct proof!'), 1)
        self.assertIn('Verify: target', result.stderr)

    def test_begin_label_is_inclusive(self):
        self.assertRejects('$c t $. th $p t $= missing $.', 'missing', '-b', 'th')
