# OEIS conjectures proved in Lean

Small conjectures recorded in entries of the [OEIS](https://oeis.org) (On-Line
Encyclopedia of Integer Sequences), each stated and proved in Lean 4 with
Mathlib, so that the proof is checked by machine.

| OEIS entry | Conjecture (author, year) | Status | Lean file |
|---|---|---|---|
| [A325498](https://oeis.org/A325498) | Every difference of consecutive terms of A036668 is 1, 2, 3 or 4 (Kimberling, 2019) | Proved and machine-checked | [OeisProofs/A325498.lean](OeisProofs/A325498.lean) |
| [A271356](https://oeis.org/A271356) | Every difference of consecutive terms of A271354, except the first, is a Fibonacci number (Kimberling, 2016) | Proved and machine-checked | [OeisProofs/A271356.lean](OeisProofs/A271356.lean) |

## What was checked

| Check | A325498 | A271356 |
|---|---|---|
| `lake build` from a clean project | Passed | Passed |
| Axioms used by the main theorem | `propext`, `Classical.choice`, `Quot.sound` | `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay of the compiled module (`leanchecker`) | Passed | Passed |
| Formal sequence compared with the OEIS data | First two terms and first difference | First 10 terms and first 30 differences |

The three axioms are Lean's standard ones. Neither file contains `sorry`,
`native_decide` or an added axiom.

Environment: Lean 4.35.0 (commit `eb6cafb`), Mathlib `v4.35.0`
(commit `56a005855ea17e0b0958f73ec801ae140b0a1679`), Ubuntu 26.04.1, on
2026-12-01. Raw output is in [logs/](logs/).

The build prints one warning per file, that the file does not use Lean's newer
module system. It does not affect the proofs.

## A325498: gaps between consecutive Hati numbers

### Statement

[A036668](https://oeis.org/A036668) lists the "Hati numbers": the numbers of
the form 2^i · 3^j · k where i + j is even and k is divisible by neither 2 nor 3.
The list starts 1, 4, 5, 6, 7, 9, 11, 13, 16, ...

[A325498](https://oeis.org/A325498) lists the differences between consecutive
Hati numbers: 3, 1, 1, 1, 2, 2, 2, 3, ... Its entry records the conjecture
that every term is 1, 2, 3 or 4.

### Proof in plain words

1. Every number divisible by neither 2 nor 3 is a Hati number: take i = j = 0,
   and 0 + 0 is even.
2. The numbers divisible by neither 2 nor 3 are exactly those that leave
   remainder 1 or 5 when divided by 6: 1, 5, 7, 11, 13, 17, ... Consecutive
   ones are 4 or 2 apart.
3. So after any number x, at least one of x + 1, x + 2, x + 3, x + 4 is a Hati
   number. The next Hati number after a Hati number x is therefore at most
   x + 4.
4. The list is increasing, so each difference is at least 1. Hence every
   difference is 1, 2, 3 or 4.

All four values do occur in the OEIS data (for example 4 − 1 = 3, 5 − 4 = 1,
9 − 7 = 2 and 41 − 37 = 4), but that remark is not part of the conjecture and
is not formalized here.

### Formal statement

```lean
def Hati : Set ℕ :=
  {n | ∃ i j k : ℕ, n = 2 ^ i * 3 ^ j * k ∧ Even (i + j) ∧ Nat.Coprime k 6}

noncomputable def hati (n : ℕ) : ℕ := Nat.nth (· ∈ Hati) n

theorem hati_succ_sub_mem (n : ℕ) :
    hati (n + 1) - hati n ∈ ({1, 2, 3, 4} : Set ℕ)
```

`Nat.nth` lists the members of a set of natural numbers in increasing order,
starting from index 0, so `hati 0, hati 1, ...` is A036668 `a(1), a(2), ...`.

The file also proves sanity checks that the definitions match the OEIS data:
0, 2 and 3 are not Hati numbers, `hati 0 = 1`, `hati 1 = 4`, and the first
difference is 3.

## A271356: gaps between consecutive products of two Fibonacci numbers

### Statement

The Fibonacci numbers are F(1) = F(2) = 1, F(3) = 2, F(4) = 3, F(5) = 5,
F(6) = 8, ... [A271354](https://oeis.org/A271354) lists, in increasing order,
the products of two distinct Fibonacci numbers that are both greater than 1:
6, 10, 15, 16, 24, 26, 39, 40, 42, 63, ...

[A271356](https://oeis.org/A271356) lists the differences between consecutive
terms: 4, 5, 1, 8, 2, 13, 1, 2, 21, 2, 3, 34, ... Its entry records the
conjecture that every term except the first is a Fibonacci number.

### Relation to known results

The analogous fact for the larger list in which 1 is allowed as a factor is
known: Clark Kimberling, "Orderings of products of Fibonacci numbers",
Fibonacci Quarterly 42:1 (2004), and the comments in
[A049998](https://oeis.org/A049998). The statement proved here is a short step
beyond those results. No proof of the exact statement was found on record, and
the proof below does not rely on them. Details are in
[logs/prior-work.md](logs/prior-work.md).

### Proof in plain words

The Fibonacci numbers greater than 1 are F(3), F(4), F(5), ..., all different.
So the products are the numbers F(i) · F(j) with 3 ≤ i < j.

**The tool.** Vajda's identity, a standard fact about Fibonacci numbers:

F(n+a) · F(n+b) − F(n) · F(n+a+b) = (−1)^n · F(a) · F(b).

It is proved in the file by induction on n.

**The order of the products.** Group the pairs (i, j) by the sum i + j.
Products in a group with a larger sum are larger. Inside one group, the pairs
with even i come first, with i going up (4, 6, 8, ...), and then the pairs
with odd i, with i going down (..., 7, 5, 3). For example the group with
i + j = 13 gives 3 · 34 = 102, then 8 · 13 = 104, then 5 · 21 = 105, then
2 · 55 = 110.

The file turns this order into an explicit rule, called `next`, that sends
each pair to the pair that should follow it, and proves two things.

1. *Each step of the rule raises the product by a Fibonacci number*, except
   the very first step. There are four kinds of step, each settled by Vajda's
   identity:
   - from even i to i + 2 in the same group, the product rises by F(j − i − 2);
   - from the last even i to the largest odd i in the same group, it rises by
     1 or 2;
   - from odd i to i − 2 in the same group, it rises by F(j − i + 2);
   - from (3, j), the last pair of its group, to (4, j), the first pair of the
     next group, it rises by 3 · F(j) − 2 · F(j) = F(j).

   The first step is the exception: it goes from 2 · 3 = 6 to 2 · 5 = 10, a
   rise of 4, and 4 is not a Fibonacci number.

2. *Every pair is reached* by starting at (3, 4) and repeating the rule. The
   rule can be run backwards, and each backward step lowers the product, so
   walking backwards from any pair must stop, and it can only stop at (3, 4).

Since every step raises the product and no pair is missed, repeating the rule
lists all the products in increasing order. That list is A271354, and by
point 1 its consecutive differences, after the first, are Fibonacci numbers.

### Formal statement

```lean
def FibProdSet : Set ℕ :=
  {m | ∃ x y : ℕ, x ∈ Set.range Nat.fib ∧ y ∈ Set.range Nat.fib ∧
    1 < x ∧ 1 < y ∧ x ≠ y ∧ m = x * y}

noncomputable def fibProd (n : ℕ) : ℕ := Nat.nth (· ∈ FibProdSet) n

theorem fibProd_succ_sub_mem_range_fib (n : ℕ) (hn : 1 ≤ n) :
    fibProd (n + 1) - fibProd n ∈ Set.range Nat.fib
```

`fibProd 0, fibProd 1, ...` is A271354 `a(1), a(2), ...`, so
`fibProd (n + 1) - fibProd n` with `n ≥ 1` runs over every term of A271356
except the first.

The file also proves that the formal definitions reproduce the OEIS data: the
first 10 terms of A271354, the first 30 terms of A271356, and that 4 is not a
Fibonacci number.

## Reproducing

Install Lean through [elan](https://github.com/leanprover/elan), then from this
folder:

```
lake update
bash scripts/check.sh A325498
bash scripts/check.sh A271356
```

`lake update` fetches Mathlib at the pinned version together with its prebuilt
files (several gigabytes). The check script builds the project and writes the
logs.

## How this was made

The statements, the proofs and the Lean code were produced with Claude, an AI
model made by Anthropic, under the direction of the repository's author. Each
proof is given above in plain words so that it can be checked by hand, and the
Lean kernel has checked the formal versions.

A search of the OEIS entries and the literature for an earlier proof is
recorded in [logs/prior-work.md](logs/prior-work.md).

## Citing

Citation details are in [CITATION.cff](CITATION.cff). On GitHub, "Cite this
repository" on the main page gives the same information in ready-made formats.

## License

Apache License 2.0; see [LICENSE](LICENSE).
