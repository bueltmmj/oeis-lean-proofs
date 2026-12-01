/-
OEIS A325498: every difference of consecutive "Hati numbers" (OEIS A036668)
is 1, 2, 3 or 4.

The OEIS entry A325498 records this as a conjecture (Clark Kimberling, May 2019).
This file states it in Lean 4 with Mathlib and proves it.

Idea of the proof: every number that is divisible by neither 2 nor 3 is a Hati
number, and such numbers are never more than 4 apart.
-/
import Mathlib

namespace OEIS.A325498

/-- OEIS A036668, the "Hati numbers": numbers of the form `2^i * 3^j * k`
with `i + j` even and `gcd(k, 6) = 1`. -/
def Hati : Set ℕ :=
  {n | ∃ i j k : ℕ, n = 2 ^ i * 3 ^ j * k ∧ Even (i + j) ∧ Nat.Coprime k 6}

/-- The Hati numbers listed in increasing order, indexed from 0, so that
`hati 0, hati 1, hati 2, ...` is A036668 `a(1), a(2), a(3), ...`. -/
noncomputable def hati (n : ℕ) : ℕ := Nat.nth (· ∈ Hati) n

/-- Every number coprime to 6 is a Hati number (take `i = j = 0`). -/
theorem mem_Hati_of_coprime {m : ℕ} (h : Nat.Coprime m 6) : m ∈ Hati :=
  ⟨0, 0, m, by simp, by simp, h⟩

/-- A number congruent to 1 or 5 modulo 6 is coprime to 6. -/
theorem coprime_six_of_mod {m : ℕ} (h : m % 6 = 1 ∨ m % 6 = 5) : Nat.Coprime m 6 := by
  have key : Nat.gcd m 6 = Nat.gcd (m % 6) 6 := by
    rw [Nat.gcd_comm m 6, Nat.gcd_rec 6 m]
  have h1 : Nat.gcd (m % 6) 6 = 1 := by
    rcases h with h | h <;> simp [h]
  exact key.trans h1

/-- There are infinitely many Hati numbers: every `6 * b + 1` is one. -/
theorem infinite_setOf_mem_Hati : {n : ℕ | n ∈ Hati}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have hmem : 6 * b + 1 ∈ Hati := mem_Hati_of_coprime (coprime_six_of_mod (by omega))
  have hle : 6 * b + 1 ≤ b := hb hmem
  omega

/-- The list of Hati numbers is strictly increasing. -/
theorem hati_strictMono : StrictMono hati :=
  Nat.nth_strictMono infinite_setOf_mem_Hati

/-- Every entry of the list is a Hati number. -/
theorem hati_mem (n : ℕ) : hati n ∈ Hati :=
  Nat.nth_mem_of_infinite infinite_setOf_mem_Hati n

/-- Every Hati number occurs in the list. -/
theorem exists_hati_eq {m : ℕ} (hm : m ∈ Hati) : ∃ k, hati k = m := by
  have h : m ∈ Set.range (Nat.nth (· ∈ Hati)) := by
    rw [Nat.range_nth_of_infinite infinite_setOf_mem_Hati]
    exact hm
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk⟩

/-- After any number `x` there is a Hati number among `x + 1, ..., x + 4`,
because one of these four numbers is congruent to 1 or 5 modulo 6. -/
theorem exists_Hati_within_four (x : ℕ) : ∃ m, m ∈ Hati ∧ x < m ∧ m ≤ x + 4 := by
  obtain ⟨d, hd1, hd4, hd⟩ :
      ∃ d, 1 ≤ d ∧ d ≤ 4 ∧ ((x + d) % 6 = 1 ∨ (x + d) % 6 = 5) := by
    have h : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
      omega
    rcases h with h | h | h | h | h | h
    · exact ⟨1, by omega, by omega, by omega⟩
    · exact ⟨4, by omega, by omega, by omega⟩
    · exact ⟨3, by omega, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by omega⟩
  exact ⟨x + d, mem_Hati_of_coprime (coprime_six_of_mod hd), by omega, by omega⟩

/-- **The conjecture in OEIS A325498 (Kimberling, 2019).**
Every difference of consecutive Hati numbers is 1, 2, 3 or 4. -/
theorem hati_succ_sub_mem (n : ℕ) :
    hati (n + 1) - hati n ∈ ({1, 2, 3, 4} : Set ℕ) := by
  have hlt : hati n < hati (n + 1) := hati_strictMono (Nat.lt_add_one n)
  obtain ⟨m, hm, hxm, hm4⟩ := exists_Hati_within_four (hati n)
  obtain ⟨k, hk⟩ := exists_hati_eq hm
  have hnk : n < k := by
    by_contra hcon
    have h : hati k ≤ hati n := hati_strictMono.monotone (not_lt.mp hcon)
    omega
  have hle : hati (n + 1) ≤ hati k := hati_strictMono.monotone (Nat.succ_le_of_lt hnk)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-! ### Sanity checks against the OEIS data

A036668 begins `1, 4, 5, 6, 7, 9, ...` and A325498 begins `3, 1, 1, 1, 2, ...`.
The checks below confirm that the formal definitions reproduce the start of
both sequences: 0, 2 and 3 are not Hati numbers, the list starts `1, 4`, and
the first difference is 3. They are not used in the main theorem.
-/

/-- Membership in `Hati` can be decided by a finite search, because the
exponents and the cofactor are all at most `n`. -/
theorem mem_Hati_iff_bounded {n : ℕ} :
    n ∈ Hati ↔ ∃ i ≤ n, ∃ j ≤ n, ∃ k ≤ n,
      n = 2 ^ i * 3 ^ j * k ∧ Even (i + j) ∧ Nat.Coprime k 6 := by
  constructor
  · rintro ⟨i, j, k, h, hij, hk⟩
    have hk0 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hk
      · exact hpos
    have h2 : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hi : i < 2 ^ i := Nat.lt_pow_self (by norm_num)
    have hj : j < 3 ^ j := Nat.lt_pow_self (by norm_num)
    have e2 : 2 ^ i ≤ n := by
      rw [h]
      calc 2 ^ i = 2 ^ i * 1 * 1 := by ring
        _ ≤ 2 ^ i * 3 ^ j * k := by gcongr
    have e3 : 3 ^ j ≤ n := by
      rw [h]
      calc 3 ^ j = 1 * 3 ^ j * 1 := by ring
        _ ≤ 2 ^ i * 3 ^ j * k := by gcongr
    have ek : k ≤ n := by
      rw [h]
      calc k = 1 * 1 * k := by ring
        _ ≤ 2 ^ i * 3 ^ j * k := by gcongr
    exact ⟨i, by omega, j, by omega, k, ek, h, hij, hk⟩
  · rintro ⟨i, -, j, -, k, -, h⟩
    exact ⟨i, j, k, h⟩

theorem zero_not_mem_Hati : 0 ∉ Hati := by
  rw [mem_Hati_iff_bounded]; decide

theorem one_mem_Hati : 1 ∈ Hati := by
  rw [mem_Hati_iff_bounded]; decide

theorem two_not_mem_Hati : 2 ∉ Hati := by
  rw [mem_Hati_iff_bounded]; decide

theorem three_not_mem_Hati : 3 ∉ Hati := by
  rw [mem_Hati_iff_bounded]; decide

theorem four_mem_Hati : 4 ∈ Hati := by
  rw [mem_Hati_iff_bounded]; decide

/-- The list of Hati numbers starts with 1. -/
theorem hati_zero : hati 0 = 1 := by
  have hle : hati 0 ≤ 1 := by
    have h0 : hati 0 = sInf {n : ℕ | n ∈ Hati} := Nat.nth_zero
    rw [h0]
    exact Nat.sInf_le one_mem_Hati
  have hne : hati 0 ≠ 0 := fun h => zero_not_mem_Hati (h ▸ hati_mem 0)
  omega

open Classical in
/-- The second Hati number is 4: the numbers 2 and 3 are skipped. -/
theorem hati_one : hati 1 = 4 := by
  have hc : Nat.count (· ∈ Hati) 4 = 1 := by
    have e : (4 : ℕ) = 0 + 1 + 1 + 1 + 1 := rfl
    rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_zero]
    simp [zero_not_mem_Hati, one_mem_Hati, two_not_mem_Hati, three_not_mem_Hati]
  have h := Nat.nth_count (p := (· ∈ Hati)) four_mem_Hati
  rw [hc] at h
  exact h

/-- The first term of A325498 is `4 - 1 = 3`, as in the OEIS data. -/
theorem first_difference : hati 1 - hati 0 = 3 := by
  simp [hati_one, hati_zero]

end OEIS.A325498

#print axioms OEIS.A325498.hati_succ_sub_mem
