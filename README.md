# mmverify.py

This is a Metamath verifier written in Python, originally by Raph Levien.

Metamath is a formal language and an associated computer program (a proof checker) for archiving, verifying, and studying mathematical proofs.  The set of proved theorems using Metamath is [one of the largest bodies of formalized mathematics](http://us.metamath.org/mm_100.html). Multiple Metamath verifiers (written in different languages by different people) are used to verify them, reducing the risk that a software defect will lead to an incorrectly verified proof.

For a quick introduction to Metamath and its goals, see the video
[Metamath Proof Explorer: A Modern Principia Mathematica](https://www.youtube.com/watch?v=8WH4Rd4UKGE).

For more information about Metamath, see the [Metamath website](http://us.metamath.org/).

You can also get the (physical) book about Metamath; see: [*Metamath: A Computer Language for Mathematical Proofs* by Norman Megill & David A. Wheeler, 2019, ISBN 9780359702237](http://www.lulu.com/shop/norman-megill-and-david-a-wheeler/metamath-a-computer-language-for-mathematical-proofs/hardcover/product-24129769.html).

## Running the verifier

Use Python 3.10 or newer. The verifier and its local tests use only the
Python standard library.

```sh
python3 mmverify.py set.mm
python3 mmverify.py --help
```

The verifier is quiet on success by default. Use `-v 2` to see each label
as its proof is checked.

## Running the tests

From the repository root, run the offline regression suite with

```sh
python3 -m unittest -v
```

The tests run the command-line verifier on small databases in temporary
directories. When fixing a bug, include a minimal input that reproduces it
and, where possible, a similar input with the opposite expected outcome.
The separate integration jobs in GitHub Actions download and verify
`set.mm`, `iset.mm` and an intentionally invalid proof.

This software is free-libre / open source software (FLOSS) released under the MIT license.
