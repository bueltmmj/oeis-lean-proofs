/-
OEIS A271356: the difference sequence of A271354, the increasing sequence of
products of two distinct Fibonacci numbers greater than 1.

The OEIS entry A271356 records the conjecture (Clark Kimberling, May 2016) that
every term except the first is a Fibonacci number. This file states it in
Lean 4 with Mathlib and proves it.

Idea of the proof. Write the products as `fib i * fib j` with `3 ≤ i < j`.
The file defines an explicit rule `next` that sends each index pair to the
pair with the next larger product, and shows:

* each step of `next` raises the product by a Fibonacci number (by Vajda's
  identity), except the very first step, from `2 * 3 = 6` to `2 * 5 = 10`;
* every index pair is reached from `(3, 4)` by repeating `next`.

So repeating `next` lists all the products in increasing order, and
consecutive products differ by Fibonacci numbers.
-/
import Mathlib

namespace OEIS.A271356

/-! ## The statement -/

/-- OEIS A271354 as a set: the products of two distinct Fibonacci numbers
greater than 1. -/
def FibProdSet : Set ℕ :=
  {m | ∃ x y : ℕ, x ∈ Set.range Nat.fib ∧ y ∈ Set.range Nat.fib ∧
    1 < x ∧ 1 < y ∧ x ≠ y ∧ m = x * y}

/-- OEIS A271354: the members of `FibProdSet` in increasing order, indexed
from 0, so that `fibProd 0, fibProd 1, ...` is A271354 `a(1), a(2), ...`. -/
noncomputable def fibProd (n : ℕ) : ℕ := Nat.nth (· ∈ FibProdSet) n

/-! ## A Fibonacci product identity -/

/-- Vajda's identity, over the integers:
`F(n+a) F(n+b) - F(n) F(n+a+b) = (-1)^n F(a) F(b)`. -/
theorem vajda (n a b : ℕ) :
    (Nat.fib (n + a) : ℤ) * Nat.fib (n + b) - Nat.fib n * Nat.fib (n + a + b)
      = (-1) ^ n * (Nat.fib a * Nat.fib b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := Nat.fib_add (n + a) (n + b)
    have h2 := Nat.fib_add n (n + a + b)
    have e : n + a + (n + b) + 1 = n + (n + a + b) + 1 := by omega
    rw [e, h2] at h1
    have h3 : (Nat.fib n : ℤ) * Nat.fib (n + a + b)
        + Nat.fib (n + 1) * Nat.fib (n + a + b + 1)
        = Nat.fib (n + a) * Nat.fib (n + b)
        + Nat.fib (n + a + 1) * Nat.fib (n + b + 1) := by
      exact_mod_cast h1
    have e1 : n + 1 + a = n + a + 1 := by omega
    have e2 : n + 1 + b = n + b + 1 := by omega
    have e3 : n + 1 + a + b = n + a + b + 1 := by omega
    rw [e3, e1, e2]
    linear_combination (-1 : ℤ) * ih - h3

/-- Vajda's identity for even `n`, as an equation between natural numbers. -/
theorem fib_mul_of_even {n a b p q r : ℕ} (hn : n % 2 = 0) (hp : p = n + a)
    (hq : q = n + b) (hr : r = n + a + b) :
    Nat.fib p * Nat.fib q = Nat.fib n * Nat.fib r + Nat.fib a * Nat.fib b := by
  subst hp hq hr
  have h := vajda n a b
  rw [Even.neg_one_pow (Nat.even_iff.mpr hn), one_mul] at h
  have h' : (Nat.fib (n + a) : ℤ) * Nat.fib (n + b)
      = Nat.fib n * Nat.fib (n + a + b) + Nat.fib a * Nat.fib b := by linarith
  exact_mod_cast h'

/-- Vajda's identity for odd `n`, as an equation between natural numbers. -/
theorem fib_mul_of_odd {n a b p q r : ℕ} (hn : n % 2 = 1) (hp : p = n + a)
    (hq : q = n + b) (hr : r = n + a + b) :
    Nat.fib n * Nat.fib r = Nat.fib p * Nat.fib q + Nat.fib a * Nat.fib b := by
  subst hp hq hr
  have h := vajda n a b
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr hn)] at h
  have h' : (Nat.fib n : ℤ) * Nat.fib (n + a + b)
      = Nat.fib (n + a) * Nat.fib (n + b) + Nat.fib a * Nat.fib b := by linarith
  exact_mod_cast h'

/-! ## The index pairs and the successor rule -/

/-- Index pairs `(i, j)` with `3 ≤ i < j`. The Fibonacci numbers greater
than 1 are `fib 3 = 2, fib 4 = 3, fib 5 = 5, ...`, all distinct. -/
abbrev Valid (p : ℕ × ℕ) : Prop := 3 ≤ p.1 ∧ p.1 < p.2

/-- The product attached to an index pair. -/
def v (p : ℕ × ℕ) : ℕ := Nat.fib p.1 * Nat.fib p.2

theorem v_mk (i j : ℕ) : v (i, j) = Nat.fib i * Nat.fib j := rfl

/-- The index pair with the next larger product.

Pairs with the same `i + j` have nearly equal products. Among them the ones
with even `i` come first, in increasing order of `i`; then the ones with odd
`i`, in decreasing order of `i`. After `(3, j)` comes the first pair with the
next value of `i + j`. -/
def next (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 2 = 0 then
    if p.1 + 4 < p.2 then (p.1 + 2, p.2 - 2)
    else if p.1 + 2 < p.2 then (p.1 + 1, p.2 - 1)
    else (p.1 - 1, p.2 + 1)
  else if 5 ≤ p.1 then (p.1 - 2, p.2 + 2)
  else if 5 ≤ p.2 then (4, p.2)
  else (3, 5)

/-- The inverse of `next` on valid pairs other than `(3, 4)`. -/
def prev (q : ℕ × ℕ) : ℕ × ℕ :=
  if q.1 % 2 = 0 then
    if 6 ≤ q.1 then (q.1 - 2, q.2 + 2) else (3, q.2)
  else if q.1 + 4 < q.2 then (q.1 + 2, q.2 - 2)
  else if q.1 + 3 ≤ q.2 then (q.1 + 1, q.2 - 1)
  else if q.1 = 3 then (3, 4)
  else (q.1 - 1, q.2 + 1)

/-- Closes a goal `(x, y) = (x', y')` between pairs of natural numbers by
linear arithmetic, or a goal whose hypotheses are contradictory. -/
macro "pair_omega" : tactic =>
  `(tactic| first
    | contradiction
    | (refine Prod.ext ?_ ?_ <;> dsimp only <;> omega))

theorem next_even_far (i c : ℕ) (he : i % 2 = 0) :
    next (i, i + c + 5) = (i + 2, i + c + 3) := by
  unfold next; dsimp only
  split_ifs <;> pair_omega

theorem next_even_three (i : ℕ) (he : i % 2 = 0) :
    next (i, i + 3) = (i + 1, i + 2) := by
  unfold next; dsimp only
  split_ifs <;> pair_omega

theorem next_even_four (i : ℕ) (he : i % 2 = 0) :
    next (i, i + 4) = (i + 1, i + 3) := by
  unfold next; dsimp only
  split_ifs <;> pair_omega

theorem next_even_one (m : ℕ) (he : (m + 1) % 2 = 0) :
    next (m + 1, m + 2) = (m, m + 3) := by
  unfold next; dsimp only
  split_ifs <;> pair_omega

theorem next_even_two (m : ℕ) (he : (m + 1) % 2 = 0) :
    next (m + 1, m + 3) = (m, m + 4) := by
  unfold next; dsimp only
  split_ifs <;> pair_omega

theorem next_odd (m c : ℕ) (ho : (m + 2) % 2 = 1) (h3 : 3 ≤ m) :
    next (m + 2, m + c + 3) = (m, m + c + 5) := by
  unfold next; dsimp only
  split_ifs <;> pair_omega

theorem next_three (j : ℕ) (h5 : 5 ≤ j) : next (3, j) = (4, j) := by
  unfold next; dsimp only
  (try split_ifs) <;> pair_omega

theorem valid_next {p : ℕ × ℕ} (hp : Valid p) : Valid (next p) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨h3, hij⟩ := hp
  dsimp only at h3 hij
  show 3 ≤ (next (i, j)).1 ∧ (next (i, j)).1 < (next (i, j)).2
  unfold next; dsimp only
  split_ifs <;> (constructor <;> dsimp only <;> omega)

/-- Each step of `next`, other than the first, raises the product by a
positive Fibonacci number. -/
theorem step {p : ℕ × ℕ} (hp : Valid p) (h34 : p ≠ (3, 4)) :
    ∃ k, 0 < Nat.fib k ∧ v (next p) = v p + Nat.fib k := by
  obtain ⟨i, j⟩ := p
  obtain ⟨h3, hij⟩ := hp
  dsimp only at h3 hij
  rcases Nat.mod_two_eq_zero_or_one i with he | ho
  · -- `i` is even
    by_cases h1 : i + 4 < j
    · obtain ⟨c, rfl⟩ : ∃ c, j = i + c + 5 := ⟨j - i - 5, by omega⟩
      refine ⟨c + 3, Nat.fib_pos.mpr (by omega), ?_⟩
      rw [next_even_far i c he, v_mk, v_mk,
        fib_mul_of_even (n := i) (a := 2) (b := c + 3) (p := i + 2) (q := i + c + 3)
          (r := i + c + 5) he (by omega) (by omega) (by omega),
        Nat.fib_two, one_mul]
    · by_cases h2 : i + 2 < j
      · rcases (by omega : j = i + 3 ∨ j = i + 4) with rfl | rfl
        · refine ⟨2, by decide, ?_⟩
          rw [next_even_three i he, v_mk, v_mk,
            fib_mul_of_even (n := i) (a := 1) (b := 2) (p := i + 1) (q := i + 2)
              (r := i + 3) he (by omega) (by omega) (by omega)]
          simp
        · refine ⟨3, by decide, ?_⟩
          rw [next_even_four i he, v_mk, v_mk,
            fib_mul_of_even (n := i) (a := 1) (b := 3) (p := i + 1) (q := i + 3)
              (r := i + 4) he (by omega) (by omega) (by omega)]
          simp
      · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
        have hm : m % 2 = 1 := by omega
        rcases (by omega : j = m + 2 ∨ j = m + 3) with rfl | rfl
        · refine ⟨2, by decide, ?_⟩
          rw [next_even_one m he, v_mk, v_mk,
            fib_mul_of_odd (n := m) (a := 1) (b := 2) (p := m + 1) (q := m + 2)
              (r := m + 3) hm (by omega) (by omega) (by omega)]
          simp
        · refine ⟨3, by decide, ?_⟩
          rw [next_even_two m he, v_mk, v_mk,
            fib_mul_of_odd (n := m) (a := 1) (b := 3) (p := m + 1) (q := m + 3)
              (r := m + 4) hm (by omega) (by omega) (by omega)]
          simp
  · -- `i` is odd
    by_cases h5 : 5 ≤ i
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c, j = m + c + 3 := ⟨j - m - 3, by omega⟩
      have hm : m % 2 = 1 := by omega
      refine ⟨c + 3, Nat.fib_pos.mpr (by omega), ?_⟩
      rw [next_odd m c ho (by omega), v_mk, v_mk,
        fib_mul_of_odd (n := m) (a := 2) (b := c + 3) (p := m + 2) (q := m + c + 3)
          (r := m + c + 5) hm (by omega) (by omega) (by omega),
        Nat.fib_two, one_mul]
    · have hi : i = 3 := by omega
      subst hi
      have hj : 5 ≤ j := by
        by_contra hcon
        have hj4 : j = 4 := by omega
        subst hj4
        exact h34 rfl
      refine ⟨j, Nat.fib_pos.mpr (by omega), ?_⟩
      have h4 : Nat.fib 4 = 3 := by decide
      have h3' : Nat.fib 3 = 2 := by decide
      rw [next_three j hj, v_mk, v_mk, h4, h3']
      ring

/-- Every step of `next` raises the product. -/
theorem v_lt_next {p : ℕ × ℕ} (hp : Valid p) : v p < v (next p) := by
  by_cases h34 : p = (3, 4)
  · subst h34
    decide
  · obtain ⟨k, hk, h⟩ := step hp h34
    omega

theorem prev_valid {q : ℕ × ℕ} (hq : Valid q) (h : q ≠ (3, 4)) : Valid (prev q) := by
  obtain ⟨a, b⟩ := q
  obtain ⟨h3, hab⟩ := hq
  dsimp only at h3 hab
  have hne : ¬(a = 3 ∧ b = 4) := fun ⟨ha, hb⟩ => h (by rw [ha, hb])
  show 3 ≤ (prev (a, b)).1 ∧ (prev (a, b)).1 < (prev (a, b)).2
  unfold prev; dsimp only
  split_ifs <;> (constructor <;> dsimp only <;> omega)

theorem next_prev {q : ℕ × ℕ} (hq : Valid q) (h : q ≠ (3, 4)) : next (prev q) = q := by
  obtain ⟨a, b⟩ := q
  obtain ⟨h3, hab⟩ := hq
  dsimp only at h3 hab
  have hne : ¬(a = 3 ∧ b = 4) := fun ⟨ha, hb⟩ => h (by rw [ha, hb])
  unfold prev; dsimp only
  split_ifs
  all_goals
    unfold next; dsimp only
    (try split_ifs) <;> pair_omega

/-! ## The enumeration -/

/-- The index pairs in order of increasing product, starting from `(3, 4)`. -/
def e : ℕ → ℕ × ℕ
  | 0 => (3, 4)
  | n + 1 => next (e n)

theorem e_zero : e 0 = (3, 4) := rfl

theorem e_succ (n : ℕ) : e (n + 1) = next (e n) := rfl

theorem e_valid : ∀ n, Valid (e n)
  | 0 => ⟨le_refl 3, by decide⟩
  | n + 1 => valid_next (e_valid n)

/-- The products in increasing order. -/
def f (n : ℕ) : ℕ := v (e n)

theorem f_lt_succ (n : ℕ) : f n < f (n + 1) := v_lt_next (e_valid n)

theorem f_strictMono : StrictMono f := strictMono_nat_of_lt_succ f_lt_succ

theorem e_succ_ne (n : ℕ) : e (n + 1) ≠ (3, 4) := by
  intro h
  have h1 : f 0 < f (n + 1) := f_strictMono (Nat.succ_pos n)
  have h2 : f (n + 1) = f 0 := by
    unfold f
    rw [h, e_zero]
  omega

/-- Consecutive products, after the first two, differ by a Fibonacci number. -/
theorem f_succ_sub (n : ℕ) (hn : 1 ≤ n) : ∃ k, f (n + 1) - f n = Nat.fib k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, -, hk⟩ := step (e_valid (m + 1)) (e_succ_ne m)
  refine ⟨k, ?_⟩
  have : f (m + 1 + 1) = f (m + 1) + Nat.fib k := by
    unfold f
    rw [e_succ (m + 1), hk]
  omega

/-- Every valid index pair occurs in the enumeration. -/
theorem reach (q : ℕ × ℕ) (hq : Valid q) : ∃ n, e n = q := by
  suffices H : ∀ N, ∀ q : ℕ × ℕ, Valid q → v q = N → ∃ n, e n = q from H _ q hq rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro q hq hN
    by_cases h34 : q = (3, 4)
    · exact ⟨0, h34.symm⟩
    · have hlt : v (prev q) < N := by
        have h := v_lt_next (prev_valid hq h34)
        rw [next_prev hq h34, hN] at h
        exact h
      obtain ⟨n, hn⟩ := ih _ hlt (prev q) (prev_valid hq h34) rfl
      exact ⟨n + 1, by rw [e_succ, hn, next_prev hq h34]⟩

/-! ## From index pairs back to the OEIS wording -/

/-- A number is a product of two distinct Fibonacci numbers greater than 1
exactly when it is `fib i * fib j` for some `3 ≤ i < j`. -/
theorem mem_FibProdSet_iff {m : ℕ} :
    m ∈ FibProdSet ↔ ∃ p : ℕ × ℕ, Valid p ∧ v p = m := by
  constructor
  · rintro ⟨x, y, ⟨a, rfl⟩, ⟨b, rfl⟩, hx, hy, hxy, rfl⟩
    have ha : 3 ≤ a := by
      by_contra hcon
      have h012 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases h012 with rfl | rfl | rfl <;> simp at hx
    have hb : 3 ≤ b := by
      by_contra hcon
      have h012 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases h012 with rfl | rfl | rfl <;> simp at hy
    have hab : a ≠ b := fun h => hxy (by rw [h])
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), ⟨ha, h⟩, rfl⟩
    · exact ⟨(b, a), ⟨hb, h⟩, Nat.mul_comm _ _⟩
  · rintro ⟨⟨i, j⟩, ⟨h3, hij⟩, rfl⟩
    dsimp only at h3 hij
    have h3' : Nat.fib 3 = 2 := by decide
    have hi : 1 < Nat.fib i := by
      have := Nat.fib_mono h3
      omega
    have hj : 1 < Nat.fib j := by
      have := Nat.fib_mono (show 3 ≤ j by omega)
      omega
    have hne : Nat.fib i ≠ Nat.fib j := by
      have hlt : Nat.fib (i - 2 + 2) < Nat.fib (j - 2 + 2) :=
        Nat.fib_add_two_strictMono (show i - 2 < j - 2 by omega)
      rw [show i - 2 + 2 = i by omega, show j - 2 + 2 = j by omega] at hlt
      omega
    exact ⟨Nat.fib i, Nat.fib j, ⟨i, rfl⟩, ⟨j, rfl⟩, hi, hj, hne, rfl⟩

theorem range_f : Set.range f = {m : ℕ | m ∈ FibProdSet} := by
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    exact mem_FibProdSet_iff.mpr ⟨e n, e_valid n, rfl⟩
  · intro hm
    obtain ⟨p, hp, rfl⟩ := mem_FibProdSet_iff.mp hm
    obtain ⟨n, hn⟩ := reach p hp
    exact ⟨n, by unfold f; rw [hn]⟩

theorem infinite_FibProdSet : {m : ℕ | m ∈ FibProdSet}.Infinite := by
  rw [← range_f]
  exact Set.infinite_range_of_injective f_strictMono.injective

/-- The explicit enumeration is the increasing list of the products. -/
theorem fibProd_eq_f : fibProd = f := by
  have h1 : StrictMono fibProd := Nat.nth_strictMono infinite_FibProdSet
  have h2 : Set.range fibProd = Set.range f := by
    have h := Nat.range_nth_of_infinite infinite_FibProdSet
    rw [range_f]
    exact h
  exact (StrictMono.range_inj_of_wellFoundedLT h1 f_strictMono).mp h2

/-! ## The theorem -/

/-- **The conjecture in OEIS A271356 (Kimberling, 2016).**
Every term of the difference sequence of A271354, except the first, is a
Fibonacci number. (The first term is `fibProd 1 - fibProd 0 = 10 - 6 = 4`.) -/
theorem fibProd_succ_sub_mem_range_fib (n : ℕ) (hn : 1 ≤ n) :
    fibProd (n + 1) - fibProd n ∈ Set.range Nat.fib := by
  rw [fibProd_eq_f]
  obtain ⟨k, hk⟩ := f_succ_sub n hn
  exact ⟨k, hk.symm⟩

/-! ## Sanity checks against the OEIS data

A271354 begins `6, 10, 15, 16, 24, 26, 39, 40, 42, 63, ...` and A271356 begins
`4, 5, 1, 8, 2, 13, 1, 2, 21, 2, 3, 34, 2, 1, 5, 55, 3, 2, 8, 89, ...`.
The checks below confirm that the formal definitions reproduce both, and that
the excluded first difference, 4, is indeed not a Fibonacci number.
-/

theorem fibProd_first_ten :
    (List.range 10).map fibProd = [6, 10, 15, 16, 24, 26, 39, 40, 42, 63] := by
  rw [fibProd_eq_f]
  decide

theorem differences_first_thirty :
    (List.range 30).map (fun n => fibProd (n + 1) - fibProd n) =
      [4, 5, 1, 8, 2, 13, 1, 2, 21, 2, 3, 34, 2, 1, 5, 55, 3, 2, 8, 89,
        5, 1, 2, 13, 144, 8, 2, 3, 21, 233] := by
  rw [fibProd_eq_f]
  decide

theorem four_not_fib : (4 : ℕ) ∉ Set.range Nat.fib := by
  rintro ⟨k, hk⟩
  by_cases h : k < 5
  · have h04 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases h04 with rfl | rfl | rfl | rfl | rfl <;> revert hk <;> decide
  · have h5 : Nat.fib 5 ≤ Nat.fib k := Nat.fib_mono (by omega)
    have h5' : Nat.fib 5 = 5 := by decide
    omega

end OEIS.A271356

#print axioms OEIS.A271356.fibProd_succ_sub_mem_range_fib
