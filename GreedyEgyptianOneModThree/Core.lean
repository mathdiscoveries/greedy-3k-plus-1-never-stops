/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GreedyEgyptianOneModThree.Defs

/-!
# Core lemmas for restricted greedy Egyptian fractions

Proves the modular congruence characterization, the prime-power factorization of
`InTrap`, the general greedy-denominator criterion, the memoryless-to-distinct
agreement theorem for small fractions, finite-prefix concatenation helpers,
and the `1 mod 3` term-count residue law.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace GreedyEgyptianOneModThree

/-- Additive congruence `CongrMod n a b` is equivalent to `a % n = b % n`. -/
theorem congrMod_iff_mod_eq {n a b : Nat} :
    CongrMod n a b ↔ a % n = b % n := by
  constructor
  · rintro ⟨s, t, h⟩
    have hmod := congrArg (· % n) h
    simpa [Nat.add_mul_mod_self_left] using hmod
  · intro h
    refine ⟨b / n, a / n, ?_⟩
    have ha := Nat.div_add_mod a n
    have hb := Nat.div_add_mod b n
    omega

/-- The 11 allowed residues modulo `25` in the `1 mod 3` staircase trap. -/
@[expose] def s5Residues : List Nat := [2, 4, 6, 7, 9, 14, 16, 17, 19, 21, 24]

private theorem trapResidues_lt : ∀ r ∈ trapResidues, r < 1050 := by decide

private theorem s5Residues_lt : ∀ r ∈ s5Residues, r < 25 := by decide

/-- `InTrap Q` is equivalent to `Q % 1050 ∈ trapResidues`. -/
theorem inTrap_iff_mod (Q : Nat) : InTrap Q ↔ Q % 1050 ∈ trapResidues := by
  constructor
  · rintro ⟨t, r, rfl, hr⟩
    have hlt := trapResidues_lt r hr
    have hmod : (1050 * t + r) % 1050 = r := by omega
    rwa [hmod]
  · intro h
    refine ⟨Q / 1050, Q % 1050, ?_, h⟩
    have hdiv := Nat.div_add_mod Q 1050
    omega

private theorem crt_42_25 (Q : Nat) :
    Q % 1050 = (925 * (Q % 42) + 126 * (Q % 25)) % 1050 := by
  omega

/-- Prime-power characterization of `InTrap Q` in terms of remainders. -/
theorem inTrap_iff_mods (Q : Nat) :
    InTrap Q ↔
      Q % 2 = 1 ∧ Q % 3 = 2 ∧ (Q % 7 = 0 ∨ Q % 7 = 5) ∧ Q % 25 ∈ s5Residues := by
  rw [inTrap_iff_mod]
  constructor
  · intro h
    have hall : ∀ r ∈ trapResidues,
        r % 2 = 1 ∧ r % 3 = 2 ∧ (r % 7 = 0 ∨ r % 7 = 5) ∧ r % 25 ∈ s5Residues := by decide
    have hr := hall (Q % 1050) h
    have h2 : Q % 1050 % 2 = Q % 2 := Nat.mod_mod_of_dvd Q (by decide)
    have h3 : Q % 1050 % 3 = Q % 3 := Nat.mod_mod_of_dvd Q (by decide)
    have h7 : Q % 1050 % 7 = Q % 7 := Nat.mod_mod_of_dvd Q (by decide)
    have h25 : Q % 1050 % 25 = Q % 25 := Nat.mod_mod_of_dvd Q (by decide)
    simpa [h2, h3, h7, h25] using hr
  · rintro ⟨h2, h3, h7, h25⟩
    have h42 : Q % 42 = 5 ∨ Q % 42 = 35 := by omega
    rw [crt_42_25 Q]
    have hchk : ∀ a ∈ ([5, 35] : List Nat), ∀ b ∈ s5Residues,
        (925 * a + 126 * b) % 1050 ∈ trapResidues := by decide
    have ha : Q % 42 ∈ ([5, 35] : List Nat) := by simp [h42]
    exact hchk (Q % 42) ha (Q % 25) h25

/-- **Prime-power factorization of the 22 trap classes modulo `1050`.** -/
theorem inTrap_iff_prime_powers (Q : Nat) :
    InTrap Q ↔
      CongrMod 2 Q 1 ∧ CongrMod 3 Q 2 ∧ (CongrMod 7 Q 0 ∨ CongrMod 7 Q 5) ∧
        ∃ r ∈ [2, 4, 6, 7, 9, 14, 16, 17, 19, 21, 24], CongrMod 25 Q r := by
  rw [inTrap_iff_mods]
  have h2 : CongrMod 2 Q 1 ↔ Q % 2 = 1 := congrMod_iff_mod_eq
  have h3 : CongrMod 3 Q 2 ↔ Q % 3 = 2 := congrMod_iff_mod_eq
  have h70 : CongrMod 7 Q 0 ↔ Q % 7 = 0 := congrMod_iff_mod_eq
  have h75 : CongrMod 7 Q 5 ↔ Q % 7 = 5 := congrMod_iff_mod_eq
  have h25 : (∃ r ∈ s5Residues, CongrMod 25 Q r) ↔ Q % 25 ∈ s5Residues := by
    constructor
    · rintro ⟨r, hr, hcr⟩
      have hlt := s5Residues_lt r hr
      have hm := congrMod_iff_mod_eq.1 hcr
      have hrm : r % 25 = r := Nat.mod_eq_of_lt hlt
      rw [hrm] at hm
      rwa [hm]
    · intro hmem
      refine ⟨Q % 25, hmem, congrMod_iff_mod_eq.2 ?_⟩
      exact (Nat.mod_eq_of_lt (Nat.mod_lt Q (by decide))).symm
  simpa [s5Residues, h2, h3, h70, h75] using
    (show (Q % 2 = 1 ∧ Q % 3 = 2 ∧ (Q % 7 = 0 ∨ Q % 7 = 5) ∧ Q % 25 ∈ s5Residues) ↔
          (Q % 2 = 1 ∧ Q % 3 = 2 ∧ (Q % 7 = 0 ∨ Q % 7 = 5) ∧
            ∃ r ∈ s5Residues, CongrMod 25 Q r) by
      simp [h25])

/-- Every `Q` in `InTrap` satisfies `77 ≤ Q`. -/
theorem inTrap_ge_77 {Q : Nat} (hQ : InTrap Q) : 77 ≤ Q := by
  rcases hQ with ⟨t, r, rfl, hr⟩
  have hge : ∀ x ∈ trapResidues, 77 ≤ x := by decide
  have := hge r hr
  omega

/-- Membership in `InProg c k d` from `d % k = c`. -/
theorem inProg_of_mod {c k d : Nat} (hmod : d % k = c) : InProg c k d := by
  refine ⟨d / k, ?_⟩
  have hdiv := Nat.div_add_mod d k
  omega

/-- Sufficient tight-bracket criterion for `IsGreedyDenom` (free of subtraction). -/
theorem isGreedyDenom_of_bounds {c k p q d : Nat} (hq : 0 < q) (hprog : InProg c k d)
    (hle : q ≤ p * d) (hlt : p * d < q + p * k) : IsGreedyDenom c k p q d := by
  refine ⟨hq, hprog, hle, fun e he hqe => ?_⟩
  rcases hprog with ⟨t, rfl⟩
  rcases he with ⟨u, rfl⟩
  by_cases htu : t ≤ u
  · have : k * t ≤ k * u := Nat.mul_le_mul_left k htu
    omega
  · have hut : u + 1 ≤ t := by omega
    have hmul : k * (u + 1) ≤ k * t := Nat.mul_le_mul_left k hut
    have hstep : k * u + c + k ≤ k * t + c := by
      have : k * (u + 1) = k * u + k := Nat.mul_succ k u
      omega
    have hpmul : p * (k * u + c + k) ≤ p * (k * t + c) := Nat.mul_le_mul_left p hstep
    have hdist : p * (k * u + c + k) = p * (k * u + c) + p * k := Nat.mul_add p (k * u + c) k
    omega

/-- Construct a `GreedyStep` from exact rational subtraction with common factor `g`. -/
theorem greedyStep_of_div {c k p q d g p' q' : Nat} (hq : 0 < q) (hq' : 0 < q')
    (hd : IsGreedyDenom c k p q d) (hnum : p * d = q + g * p') (hden : q * d = g * q') :
    GreedyStep c k (p, q) (p', q') := by
  refine ⟨hq, hq', d, hd, ?_⟩
  calc
    p' * (q * d) + q * q' = p' * (g * q') + q * q' := by rw [hden]
    _ = g * p' * q' + q * q' := by
      have h1 : p' * (g * q') = g * p' * q' := by
        rw [← Nat.mul_assoc, Nat.mul_comm p' g]
      rw [h1]
    _ = (g * p' + q) * q' := (Nat.add_mul (g * p') q q').symm
    _ = (q + g * p') * q' := by rw [Nat.add_comm (g * p') q]
    _ = p * d * q' := by rw [← hnum]

/-- One step from a small fraction (`c * p < q`, `k * p ≤ q`) forces `y.1 * d < y.2`
and preserves the smallness bounds with `c + k ≤ d`. -/
theorem greedy_step_shrink {c k p q d p' q' : Nat} (hk : 0 < k)
    (hq : 0 < q) (hq' : 0 < q') (hcp : c * p < q) (hkp : k * p ≤ q)
    (hd : IsGreedyDenom c k p q d)
    (heq : p' * (q * d) + q * q' = p * d * q') :
    c + k ≤ d ∧ p' * d < q' ∧ c * p' < q' ∧ k * p' ≤ q' := by
  rcases hd with ⟨_, ⟨t, rfl⟩, hle, hmin⟩
  have hp_pos : 0 < p := by
    by_cases hp0 : p = 0
    · subst hp0; simp at hle; omega
    · omega
  have ht_pos : 0 < t := by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Nat.mul_zero, Nat.zero_add] at hle
      rw [Nat.mul_comm] at hle
      omega
    · omega
  have hd_ge : c + k ≤ k * t + c := by
    have : k * 1 ≤ k * t := Nat.mul_le_mul_left k ht_pos
    omega
  have hprev_lt : p * (k * (t - 1) + c) < q := by
    by_cases hle' : q ≤ p * (k * (t - 1) + c)
    · have hdom := hmin (k * (t - 1) + c) ⟨t - 1, rfl⟩ hle'
      have : k * (t - 1) + k = k * t := by
        calc
          k * (t - 1) + k = k * ((t - 1) + 1) := (Nat.mul_succ k (t - 1)).symm
          _ = k * t := by rw [Nat.sub_add_cancel ht_pos]
      omega
    · omega
  have hpd_lt : p * (k * t + c) < 2 * q := by
    have hstep : k * t + c = (k * (t - 1) + c) + k := by
      have : k * (t - 1) + k = k * t := by
        calc
          k * (t - 1) + k = k * ((t - 1) + 1) := (Nat.mul_succ k (t - 1)).symm
          _ = k * t := by rw [Nat.sub_add_cancel ht_pos]
      omega
    rw [hstep, Nat.mul_add]
    have hpk : p * k ≤ q := by rw [Nat.mul_comm]; exact hkp
    omega
  have hmul_lt : p * (k * t + c) * q' < 2 * q * q' := Nat.mul_lt_mul_of_pos_right hpd_lt hq'
  have hq_left : q * (p' * (k * t + c)) + q * q' = p' * (q * (k * t + c)) + q * q' := by
    have : q * (p' * (k * t + c)) = p' * (q * (k * t + c)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm q p', Nat.mul_assoc]
    rw [this]
  have hlt_q : q * (p' * (k * t + c)) < q * q' := by
    have h2 : 2 * q * q' = q * q' + q * q' := by
      have : 2 * q = q + q := Nat.two_mul q
      rw [this, Nat.add_mul]
    omega
  have hpd'_lt : p' * (k * t + c) < q' := Nat.lt_of_mul_lt_mul_left hlt_q
  have hck_le : p' * (c + k) ≤ p' * (k * t + c) := Nat.mul_le_mul_left p' hd_ge
  have hck_lt : p' * (c + k) < q' := Nat.lt_of_le_of_lt hck_le hpd'_lt
  have hdist : p' * (c + k) = p' * c + p' * k := Nat.mul_add p' c k
  have hcp' : c * p' < q' := by
    rw [Nat.mul_comm]
    omega
  have hkp' : k * p' ≤ q' := by
    rw [Nat.mul_comm]
    omega
  exact ⟨hd_ge, hpd'_lt, hcp', hkp'⟩

/-- Strictly increasing sequence avoids all earlier terms in `(List.range n).map D`. -/
theorem not_mem_range_map_of_strict_mono {D : Nat → Nat}
    (hmono : ∀ n : Nat, D n < D (n + 1)) :
    ∀ n : Nat, D n ∉ (List.range n).map D := by
  have hlt : ∀ {i j : Nat}, i < j → D i < D j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i = j
      · subst h; exact hmono i
      · exact Nat.lt_trans (ih (by omega)) (hmono j)
  intro n hmem
  rcases List.mem_map.1 hmem with ⟨i, hi, hEq⟩
  have hil : i < n := List.mem_range.1 hi
  have := hlt hil
  omega

private theorem isGreedyDenom_unique {c k p q d1 d2 : Nat}
    (h1 : IsGreedyDenom c k p q d1) (h2 : IsGreedyDenom c k p q d2) : d1 = d2 := by
  have h12 : d1 ≤ d2 := h1.2.2.2 d2 h2.2.1 h2.2.2.1
  have h21 : d2 ≤ d1 := h2.2.2.2 d1 h1.2.1 h1.2.2.1
  omega

/-- **Strict denominator growth and memoryless-to-distinct implication, for `0 < c`, `0 < k`,
`0 < q`, `c * p < q` and `k * p ≤ q`.** -/
theorem greedy_never_stops_implies_distinct (c k p q : Nat) (hc : 0 < c) (hk : 0 < k)
    (hq : 0 < q) (hcp : c * p < q) (hkp : k * p ≤ q) :
    (∀ s : Nat → Nat × Nat, s 0 = (p, q) → (∀ n : Nat, GreedyStep c k (s n) (s (n + 1))) →
      ∀ n d1 d2 : Nat, IsGreedyDenom c k (s n).1 (s n).2 d1 →
        IsGreedyDenom c k (s (n + 1)).1 (s (n + 1)).2 d2 → d1 < d2) ∧
    (GreedyNeverStops c k p q → DistinctGreedyNeverStops c k p q) := by
  have _ := hc
  have hstrict : ∀ s : Nat → Nat × Nat, s 0 = (p, q) →
      (∀ n : Nat, GreedyStep c k (s n) (s (n + 1))) →
      ∀ n d1 d2 : Nat, IsGreedyDenom c k (s n).1 (s n).2 d1 →
        IsGreedyDenom c k (s (n + 1)).1 (s (n + 1)).2 d2 → d1 < d2 := by
    intro s hs0 hsteps
    let D : Nat → Nat := fun n => Classical.choose (hsteps n).2.2
    have hD : ∀ n, IsGreedyDenom c k (s n).1 (s n).2 (D n) ∧
        (s (n + 1)).1 * ((s n).2 * D n) + (s n).2 * (s (n + 1)).2 =
          (s n).1 * D n * (s (n + 1)).2 :=
      fun n => Classical.choose_spec (hsteps n).2.2
    have hinv : ∀ n, 0 < (s n).2 ∧ c * (s n).1 < (s n).2 ∧ k * (s n).1 ≤ (s n).2 := by
      intro n
      induction n with
      | zero => rw [hs0]; exact ⟨hq, hcp, hkp⟩
      | succ n ih =>
        have hsn1 : 0 < (s (n + 1)).2 := (hsteps n).2.1
        have hsh := greedy_step_shrink hk ih.1 hsn1 ih.2.1 ih.2.2 (hD n).1 (hD n).2
        exact ⟨hsn1, hsh.2.2.1, hsh.2.2.2⟩
    intro n d1 d2 hd1 hd2
    have eq1 : d1 = D n := isGreedyDenom_unique hd1 (hD n).1
    have eq2 : d2 = D (n + 1) := isGreedyDenom_unique hd2 (hD (n + 1)).1
    subst eq1; subst eq2
    have hsh := greedy_step_shrink hk (hinv n).1 (hsteps n).2.1 (hinv n).2.1
      (hinv n).2.2 (hD n).1 (hD n).2
    have hnext_le : (s (n + 1)).2 ≤ (s (n + 1)).1 * D (n + 1) := (hD (n + 1)).1.2.2.1
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hsh.2.1 hnext_le)
  refine ⟨hstrict, fun h => ?_⟩
  rcases h with ⟨s, hs0, hsteps⟩
  let D : Nat → Nat := fun n => Classical.choose (hsteps n).2.2
  have hD : ∀ n, IsGreedyDenom c k (s n).1 (s n).2 (D n) ∧
      (s (n + 1)).1 * ((s n).2 * D n) + (s n).2 * (s (n + 1)).2 =
        (s n).1 * D n * (s (n + 1)).2 :=
    fun n => Classical.choose_spec (hsteps n).2.2
  have hmono : ∀ n, D n < D (n + 1) := fun n =>
    hstrict s hs0 hsteps n (D n) (D (n + 1)) (hD n).1 (hD (n + 1)).1
  have hnotmem := not_mem_range_map_of_strict_mono hmono
  refine ⟨s, D, hs0, hq, fun n => ?_⟩
  refine ⟨(hsteps n).2.1, ?_, (hD n).2⟩
  refine ⟨(hD n).1.1, (hD n).1.2.1, hnotmem n, (hD n).1.2.2.1,
    fun e he _ hqe => (hD n).1.2.2.2 e he hqe⟩

/-- Prepend a single `GreedyStep` onto an infinite `GreedyNeverStops` orbit. -/
theorem greedy_never_stops_cons {c k p q p' q' : Nat}
    (hstep : GreedyStep c k (p, q) (p', q')) (hrest : GreedyNeverStops c k p' q') :
    GreedyNeverStops c k p q := by
  rcases hrest with ⟨s, hs0, hsteps⟩
  refine ⟨fun n => match n with | 0 => (p, q) | n + 1 => s n, rfl, fun n => ?_⟩
  cases n with
  | zero =>
    simpa [hs0] using hstep
  | succ n =>
    exact hsteps n

/-- **Term-count residue law:** any `1 mod 3` distinct unit-fraction sum for `p / q` has `|ds| * q ≡ p (mod 3)`. -/
theorem stopping_term_count_mod_three (p q : Nat) (ds : List Nat)
    (h : IsDistinctUnitFractionSum 1 3 p q ds) :
    CongrMod 3 (ds.length * q) p := by
  rcases h with ⟨_, hprog, _, heq⟩
  have hsum : ∀ ls : List Nat, (∀ d ∈ ls, InProg 1 3 d) →
      (unitSum ls).2 % 3 = 1 ∧ (unitSum ls).1 % 3 = ls.length % 3 := by
    intro ls
    induction ls with
    | nil =>
      intro _
      simp [unitSum]
    | cons d tl ih =>
      intro hall
      have hd : InProg 1 3 d := hall d (List.mem_cons_self ..)
      rcases hd with ⟨t, rfl⟩
      have htl := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hd_mod : (3 * t + 1) % 3 = 1 := by omega
      simp only [unitSum, List.length_cons]
      constructor
      · rw [Nat.mul_mod, htl.1, hd_mod]
      · rw [Nat.add_mod, Nat.mul_mod, htl.1, htl.2, hd_mod]
        omega
  have hu := hsum ds (fun d hd => (hprog d hd).1)
  apply congrMod_iff_mod_eq.2
  have hmod := congrArg (· % 3) heq
  rw [Nat.mul_mod p, hu.1, Nat.mul_mod (unitSum ds).1, hu.2] at hmod
  rw [Nat.mul_mod]
  omega

end GreedyEgyptianOneModThree
