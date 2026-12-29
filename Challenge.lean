/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Palomar Challenge: Non-Termination of Restricted Greedy Egyptian Fractions

Pure core Lean 4.35 statement specification (zero Mathlib imports) for Erdős Problem #282
on `1 mod 3` (`mod 1050`, witnesses `3/17`, `1/77`, `1/119`), `1 mod 6`, and `5 mod 7`
(`mod 5439`, witness `2/31`). Prior `1 mod 3` proof (`1/119`, 6 classes): Ilia Pauzner,
`google-deepmind/formal-conjectures` PR #7716. Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace GreedyEgyptianOneModThree

/-- `d` belongs to the arithmetic progression `c, c + k, c + 2k, …`. -/
def InProg (c k d : Nat) : Prop := ∃ t : Nat, d = k * t + c

/-- For positive `q`, `d` is the least positive member of the progression
`c, c + k, c + 2k, …` with `q ≤ p * d`. -/
def IsGreedyDenom (c k p q d : Nat) : Prop :=
  0 < q ∧ InProg c k d ∧ q ≤ p * d ∧ ∀ e : Nat, InProg c k e → q ≤ p * e → d ≤ e

/-- One step of the memoryless restricted greedy algorithm (`y = x - 1 / d` as rationals). -/
def GreedyStep (c k : Nat) (x y : Nat × Nat) : Prop :=
  0 < x.2 ∧ 0 < y.2 ∧ ∃ d : Nat, IsGreedyDenom c k x.1 x.2 d ∧
    y.1 * (x.2 * d) + x.2 * y.2 = x.1 * d * y.2

/-- The memoryless restricted greedy algorithm started at `p / q` never terminates. -/
def GreedyNeverStops (c k p q : Nat) : Prop :=
  ∃ s : Nat → Nat × Nat, s 0 = (p, q) ∧ ∀ n : Nat, GreedyStep c k (s n) (s (n + 1))

/-- For positive `q`, `d` is the least unused positive member of the progression
`c, c + k, c + 2k, …` with `q ≤ p * d`. -/
def IsDistinctGreedyDenom (c k : Nat) (used : List Nat) (p q d : Nat) : Prop :=
  0 < q ∧ InProg c k d ∧ d ∉ used ∧ q ≤ p * d ∧
    ∀ e : Nat, InProg c k e → e ∉ used → q ≤ p * e → d ≤ e

/-- The distinct-denominator restricted greedy algorithm (Erdős #282) from `p / q` never stops. -/
def DistinctGreedyNeverStops (c k p q : Nat) : Prop :=
  ∃ (s : Nat → Nat × Nat) (D : Nat → Nat), s 0 = (p, q) ∧ 0 < q ∧
    ∀ n : Nat, 0 < (s (n + 1)).2 ∧
      IsDistinctGreedyDenom c k ((List.range n).map D) (s n).1 (s n).2 (D n) ∧
      (s (n + 1)).1 * ((s n).2 * D n) + (s n).2 * (s (n + 1)).2 =
        (s n).1 * D n * (s (n + 1)).2

/-- For a list of positive denominators the pair represents the unreduced reciprocal sum.
A zero entry makes its second component zero. -/
def unitSum : List Nat → Nat × Nat
  | [] => (0, 1)
  | d :: ds => ((unitSum ds).2 + (unitSum ds).1 * d, (unitSum ds).2 * d)

/-- For positive `q`, `p / q` equals the sum of reciprocals over the duplicate-free list `ds`
of positive members of the progression `c, c + k, c + 2k, …`. -/
def IsDistinctUnitFractionSum (c k p q : Nat) (ds : List Nat) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, InProg c k d ∧ 0 < d) ∧ 0 < q ∧
    p * (unitSum ds).2 = (unitSum ds).1 * q

/-- The 22 trap residues modulo `1050` for the `1 mod 3` six-step staircase. -/
def trapResidues : List Nat :=
  [77, 89, 119, 131, 257, 299, 329, 341, 371, 467, 509, 539, 581, 677, 707, 719,
    749, 791, 917, 929, 959, 971]

/-- `Q` lies in one of the 22 trap residue classes modulo `1050`. -/
def InTrap (Q : Nat) : Prop := ∃ t r : Nat, Q = 1050 * t + r ∧ r ∈ trapResidues

/-- The 2 trap residues modulo `5439 = 3 · 49 · 37` for the `5 mod 7` companion cycle. -/
def trap57Residues : List Nat := [5254, 5401]

/-- `Q` lies in one of the 2 trap residue classes modulo `5439`. -/
def InTrap57 (Q : Nat) : Prop := ∃ t r : Nat, Q = 5439 * t + r ∧ r ∈ trap57Residues

/-- `a ≡ b (mod n)`, stated purely additively without subtraction or remainder. -/
def CongrMod (n a b : Nat) : Prop := ∃ s t : Nat, a + n * s = b + n * t

/-- `x` equals `a / b` with `a / b` in lowest terms and positive denominators. -/
def IsLowestTerms (x : Nat × Nat) (a b : Nat) : Prop :=
  0 < x.2 ∧ 0 < b ∧ x.1 * b = a * x.2 ∧ Nat.gcd a b = 1

/-- **Prime-power factorization of the 22 trap classes modulo `1050`.** -/
theorem inTrap_iff_prime_powers (Q : Nat) :
    InTrap Q ↔
      CongrMod 2 Q 1 ∧ CongrMod 3 Q 2 ∧ (CongrMod 7 Q 0 ∨ CongrMod 7 Q 5) ∧
        ∃ r ∈ [2, 4, 6, 7, 9, 14, 16, 17, 19, 21, 24], CongrMod 25 Q r := by
  sorry

/-- **Strict denominator growth and memoryless-to-distinct implication, for `0 < c`, `0 < k`,
`0 < q`, `c * p < q` and `k * p ≤ q`.** -/
theorem greedy_never_stops_implies_distinct (c k p q : Nat) (hc : 0 < c) (hk : 0 < k)
    (hq : 0 < q) (hcp : c * p < q) (hkp : k * p ≤ q) :
    (∀ s : Nat → Nat × Nat, s 0 = (p, q) → (∀ n : Nat, GreedyStep c k (s n) (s (n + 1))) →
      ∀ n d1 d2 : Nat, IsGreedyDenom c k (s n).1 (s n).2 d1 →
        IsGreedyDenom c k (s (n + 1)).1 (s (n + 1)).2 d2 → d1 < d2) ∧
    (GreedyNeverStops c k p q → DistinctGreedyNeverStops c k p q) := by
  sorry

/-- **Six-step staircase (`1, 2, 3, 4, 5, 6`) and closure on all 22 classes modulo `1050`.** -/
theorem trap_six_step_staircase (Q : Nat) (hQ : InTrap Q) :
    ∃ s : Nat → Nat × Nat, s 0 = (1, Q) ∧ (∀ n : Nat, GreedyStep 1 3 (s n) (s (n + 1))) ∧
      ∀ b : Nat, ∃ q0 q1 q2 q3 q4 q5 : Nat, InTrap q0 ∧
        IsLowestTerms (s (6 * b)) 1 q0 ∧ IsLowestTerms (s (6 * b + 1)) 2 q1 ∧
        IsLowestTerms (s (6 * b + 2)) 3 q2 ∧ IsLowestTerms (s (6 * b + 3)) 4 q3 ∧
        IsLowestTerms (s (6 * b + 4)) 5 q4 ∧ IsLowestTerms (s (6 * b + 5)) 6 q5 := by
  sorry

/-- **Non-termination on the full 22-class `1 mod 3` trap (distinct and memoryless forms).** -/
theorem inTrap_never_stops (Q : Nat) (hQ : InTrap Q) :
    DistinctGreedyNeverStops 1 3 1 Q ∧ GreedyNeverStops 1 3 1 Q := by
  sorry

/-- **Witness `3/17` for `1 mod 3`: finite distinct sum `[7, 34, 238]`, yet greedy never terminates.** -/
theorem three_seventeenths_counterexample :
    DistinctGreedyNeverStops 1 3 3 17 ∧ GreedyNeverStops 1 3 3 17 ∧
      IsDistinctUnitFractionSum 1 3 3 17 [7, 34, 238] := by
  sorry

/-- **Witness `1/77` for `1 mod 3`: smallest denominator `77` (largest unit fraction) in the 22-class trap.** -/
theorem one_seventy_seventh_counterexample :
    DistinctGreedyNeverStops 1 3 1 77 ∧ GreedyNeverStops 1 3 1 77 ∧
      IsDistinctUnitFractionSum 1 3 1 77 [88, 616] := by
  sorry

/-- **Witness `1/119` for `1 mod 3`: PR #7716 witness inside the 22-class trap.** -/
theorem one_one_hundred_nineteenth_counterexample :
    DistinctGreedyNeverStops 1 3 1 119 ∧ GreedyNeverStops 1 3 1 119 ∧
      IsDistinctUnitFractionSum 1 3 1 119 [136, 952] := by
  sorry

/-- **Progression `1 mod 6`: non-termination on all `InTrap` starts and `3/17`, plus `1/77` sum.** -/
theorem one_mod_six_never_stops :
    (∀ Q : Nat, InTrap Q → DistinctGreedyNeverStops 1 6 1 Q ∧ GreedyNeverStops 1 6 1 Q) ∧
      DistinctGreedyNeverStops 1 6 3 17 ∧ GreedyNeverStops 1 6 3 17 ∧
      IsDistinctUnitFractionSum 1 6 1 77 [85, 1285, 4369, 4675, 764575] := by
  sorry

/-- **Companion `5 mod 7` trap invariant modulo `5439`.** -/
theorem inTrap57_never_stops (Q : Nat) (hQ : InTrap57 Q) :
    DistinctGreedyNeverStops 5 7 1 Q ∧ GreedyNeverStops 5 7 1 Q := by
  sorry

/-- **Witness `2/31` for `5 mod 7`: explicit 8-term distinct sum, yet greedy never terminates.** -/
theorem two_thirty_firsts_five_mod_seven_counterexample :
    DistinctGreedyNeverStops 5 7 2 31 ∧ GreedyNeverStops 5 7 2 31 ∧
      IsDistinctUnitFractionSum 5 7 2 31
        [33, 40, 152, 572, 1475, 4842, 868775, 3902652] := by
  sorry

/-- **Term-count residue law:** any `1 mod 3` distinct unit-fraction sum for `p / q` has `|ds| * q ≡ p (mod 3)`. -/
theorem stopping_term_count_mod_three (p q : Nat) (ds : List Nat)
    (h : IsDistinctUnitFractionSum 1 3 p q ds) :
    CongrMod 3 (ds.length * q) p := by
  sorry

/-- **Seven-phase periodic numerator staircase (`1, 1, 3, 7, 1, 3, 1`) and closure on `InTrap57`.** -/
theorem trap57_seven_step_staircase (Q : Nat) (hQ : InTrap57 Q) :
    ∃ s : Nat → Nat × Nat, s 0 = (1, Q) ∧ (∀ n : Nat, GreedyStep 5 7 (s n) (s (n + 1))) ∧
      ∀ b : Nat, ∃ q0 q1 q2 q3 q4 q5 q6 : Nat, InTrap57 q0 ∧
        IsLowestTerms (s (7 * b)) 1 q0 ∧ IsLowestTerms (s (7 * b + 1)) 1 q1 ∧
        IsLowestTerms (s (7 * b + 2)) 3 q2 ∧ IsLowestTerms (s (7 * b + 3)) 7 q3 ∧
        IsLowestTerms (s (7 * b + 4)) 1 q4 ∧ IsLowestTerms (s (7 * b + 5)) 3 q5 ∧
        IsLowestTerms (s (7 * b + 6)) 1 q6 := by
  sorry

/-- **Common `1 mod 3` and `1 mod 6` greedy orbits from every `InTrap` start and from `3/17`.** -/
theorem common_orbit_one_mod_three_and_six :
    (∀ Q : Nat, InTrap Q →
      ∃ (s : Nat → Nat × Nat) (D : Nat → Nat), s 0 = (1, Q) ∧
        ∀ n : Nat,
          IsGreedyDenom 1 3 (s n).1 (s n).2 (D n) ∧
          IsGreedyDenom 1 6 (s n).1 (s n).2 (D n) ∧
          GreedyStep 1 3 (s n) (s (n + 1)) ∧
          GreedyStep 1 6 (s n) (s (n + 1))) ∧
    (∃ (s : Nat → Nat × Nat) (D : Nat → Nat), s 0 = (3, 17) ∧
      ∀ n : Nat,
        IsGreedyDenom 1 3 (s n).1 (s n).2 (D n) ∧
        IsGreedyDenom 1 6 (s n).1 (s n).2 (D n) ∧
        GreedyStep 1 3 (s n) (s (n + 1)) ∧
        GreedyStep 1 6 (s n) (s (n + 1))) := by
  sorry

/-- **One-step `1 mod 3` staircase update (`a = 1` with `q ≡ 2 (mod 3)`, and `a ≥ 2` with `q + 1 = a * m`, `3 ∣ m`).** -/
theorem greedy_one_mod_three_single_step :
    (∀ q : Nat, 0 < q → CongrMod 3 q 2 →
      IsGreedyDenom 1 3 1 q (q + 2) ∧
        GreedyStep 1 3 (1, q) (2, q * (q + 2)) ∧
        q * (q + 2) + 1 = (q + 1) * (q + 1)) ∧
    (∀ a q m : Nat, 2 ≤ a → 0 < q → q + 1 = a * m → CongrMod 3 m 0 →
      IsGreedyDenom 1 3 a q (m + 1) ∧
        a * (m + 1) = q + (a + 1) ∧
        GreedyStep 1 3 (a, q) (a + 1, q * (m + 1)) ∧
        q * (m + 1) + 1 = m * (q + a)) := by
  sorry

/-- **First four `1 mod 3` greedy steps from `1 / Q` for `Q + 1 = 6 * c` (`c ≥ 1`).** -/
theorem one_mod_three_first_four_steps (c Q : Nat) (hc : 0 < c) (hQ : Q + 1 = 6 * c) :
    let s := c * c
    let d1 := 6 * c + 1
    let q1 := Q * d1
    let d2 := 18 * s + 1
    let q2 := q1 * d2
    let m3 := 6 * s * (36 * s + 1)
    let d3 := m3 + 1
    let q3 := q2 * d3
    let m4 := 3 * s * (36 * s + 1) * (324 * s * s + 9 * s + 1)
    let d4 := m4 + 1
    IsGreedyDenom 1 3 1 Q d1 ∧
      IsGreedyDenom 1 3 2 q1 d2 ∧
      IsGreedyDenom 1 3 3 q2 d3 ∧
      IsGreedyDenom 1 3 4 q3 d4 ∧
      GreedyStep 1 3 (1, Q) (2, q1) ∧
      GreedyStep 1 3 (2, q1) (3, q2) ∧
      GreedyStep 1 3 (3, q2) (4, q3) ∧
      GreedyStep 1 3 (4, q3) (5, q3 * d4) ∧
      q1 + 1 = 36 * s ∧
      q3 + 1 = 4 * m4 ∧
      CongrMod 3 m4 0 ∧
      4 * d4 = q3 + 5 ∧
      IsLowestTerms (2, q1) 2 q1 ∧
      IsLowestTerms (3, q2) 3 q2 ∧
      IsLowestTerms (4, q3) 4 q3 := by
  sorry

/-- **Modulo-`5` dichotomy for `m4`, `q3`, and `d4` at step 4 from `1 / Q` (`Q + 1 = 6 * c`).** -/
theorem one_mod_three_step4_mod_five (c Q : Nat) (hc : 0 < c) (hQ : Q + 1 = 6 * c) :
    let s := c * c
    let d1 := 6 * c + 1
    let q1 := Q * d1
    let d2 := 18 * s + 1
    let q2 := q1 * d2
    let m3 := 6 * s * (36 * s + 1)
    let d3 := m3 + 1
    let q3 := q2 * d3
    let m4 := 3 * s * (36 * s + 1) * (324 * s * s + 9 * s + 1)
    let d4 := m4 + 1
    (CongrMod 5 m4 0 ∨ CongrMod 5 m4 4) ∧
      (CongrMod 5 m4 4 ↔ CongrMod 5 q3 0 ∧ CongrMod 5 d4 0) ∧
      (CongrMod 5 m4 0 ↔ CongrMod 5 c 0 ∨ CongrMod 5 c 2 ∨ CongrMod 5 c 3) := by
  sorry

end GreedyEgyptianOneModThree
