/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Definitions of `GreedyEgyptianOneModThree`

Verbatim copies of the definitions in `Challenge.lean`; the verification gate checks
that the two agree as kernel terms.

Generated and checked by AI systems.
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

end GreedyEgyptianOneModThree
