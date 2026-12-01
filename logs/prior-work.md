# Prior work

Searched on 2026-12-01: the OEIS entries themselves, the linked literature, and
a general web search. The search of forums and mailing lists was not
exhaustive, so a proof published somewhere the entries do not cite cannot be
ruled out.

## A271356 (differences of products of two distinct Fibonacci numbers > 1)

**The exact statement was not found proved anywhere.** The OEIS entry
[A271356](https://oeis.org/A271356) still records it as a conjecture, cites no
proof, and was last changed on 2016-05-13.

**Closely related results are known**, and the statement is a short step
beyond them:

- Clark Kimberling, "Orderings of products of Fibonacci numbers", Fibonacci
  Quarterly 42:1 (2004), pp. 28-35
  ([PDF](https://www.fq.math.ca/Papers1/42-1/quartkimberling01_2004.pdf)).
  Theorem 1 orders all products F(i) · F(j) with 2 ≤ i ≤ j and shows that
  consecutive differences are Fibonacci numbers. Corollary 2 gives the same
  conclusion for products of two distinct Fibonacci numbers. Both allow the
  factor F(2) = 1, so each Fibonacci number is itself in their list.
- [A049998](https://oeis.org/A049998) (differences of
  [A049997](https://oeis.org/A049997), the numbers F(i) · F(j)) records the
  same fact, conjectured by David W. Wilson and proved by Franklin T.
  Adams-Watters and Don Reble in December 2005, with Reble's proof in the
  comments. That proof uses the same ordering as the one in this repository:
  between two consecutive Fibonacci numbers, even indices going up and then odd
  indices going down.
- [A271354](https://oeis.org/A271354) states in a comment which products lie
  between two consecutive Fibonacci numbers, and names the least and the
  greatest of them.

**What is different in A271356.** Its list excludes the factor 1, so the
Fibonacci numbers themselves are removed from the list above. Removing one
merges the two gaps on either side of it into a single gap, from 2 · F(j) to
3 · F(j), and that gap is F(j). So the conjecture follows from the known
ordering with one extra line. The first difference, 10 − 6 = 4, is the one
place where this fails, which is why the conjecture excludes it.

**What this repository adds.** A complete, self-contained proof of the exact
statement, checked by the Lean kernel. It does not rely on the 2004 paper; it
proves the ordering directly from Vajda's identity.

**Benchmarks.** Neither A271356 nor A271354 appears in the file listing of
`epoch-research/LeanOpenProblems` (the "OEIS Open" benchmark of 492
conjectures) or in `google-deepmind/formal-conjectures`, as checked on
2026-12-01.

## A325498 (differences of consecutive Hati numbers)

No proof is recorded in [A325498](https://oeis.org/A325498) (last changed
2020-11-26) or in [A036668](https://oeis.org/A036668). The statement is a
two-line consequence of the definition, so it is unlikely to appear in the
literature, and no literature search was made for it beyond the two entries.
It is not in either benchmark listing above.
