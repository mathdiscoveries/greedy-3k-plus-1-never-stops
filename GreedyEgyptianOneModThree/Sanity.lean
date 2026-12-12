/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GreedyEgyptianOneModThree.Core
public import GreedyEgyptianOneModThree.OneModThree
public import GreedyEgyptianOneModThree.FiveModSeven

/-!
# Sanity checks and leading-binder hypothesis-satisfiability witnesses

Positive and negative (planted-mutant) tests for every definition of `Challenge.lean`,
plus nine leading-binder hypothesis-satisfiability witnesses (and binder-inhabitation
checks where no hypothesis binders are present) for the top-level quantified theorems
(quantifiers nested inside conjunctions, such as the branches of
`greedy_one_mod_three_single_step`, are not listed separately here).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace GreedyEgyptianOneModThree

/-! ### Definition tests (affirmative and negative for every definition) -/

theorem inProg_pos : InProg 1 3 7 := ⟨2, rfl⟩
theorem inProg_neg : ¬ InProg 1 3 6 := by
  rintro ⟨t, ht⟩; omega

theorem isGreedyDenom_pos : IsGreedyDenom 1 3 3 17 7 :=
  isGreedyDenom_of_bounds (by decide) ⟨2, rfl⟩ (by decide) (by decide)
theorem isGreedyDenom_neg : ¬ IsGreedyDenom 1 3 3 17 10 := by
  rintro ⟨_, _, _, hmin⟩
  have hle := hmin 7 ⟨2, rfl⟩ (by decide)
  omega
theorem isGreedyDenom_zero_q_neg : ¬ IsGreedyDenom 1 3 1 0 1 := by
  rintro ⟨hq, _, _, _⟩
  omega

theorem greedyStep_pos : GreedyStep 1 3 (1, 5) (2, 35) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨2, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)
theorem greedyStep_neg : ¬ GreedyStep 1 3 (0, 5) (0, 5) := by
  rintro ⟨_, _, d, ⟨_, _, hle, _⟩, _⟩
  simp at hle

theorem greedyNeverStops_pos : GreedyNeverStops 1 3 1 77 :=
  one_seventy_seventh_counterexample.2.1
theorem greedyNeverStops_neg : ¬ GreedyNeverStops 1 3 1 4 := by
  rintro ⟨s, hs0, hsteps⟩
  have h0 := hsteps 0
  rw [hs0] at h0
  rcases h0 with ⟨_, h1pos, d, hd, heq⟩
  have hd_eq : d = 4 := by
    have hge4 : 4 ≤ d := by
      have := hd.2.2.1
      omega
    have hle4 : d ≤ 4 := hd.2.2.2 4 ⟨1, rfl⟩ (by decide)
    omega
  subst hd_eq
  have hs1_zero : (s 1).1 = 0 := by
    have hmul : (s 1).1 * 16 + 4 * (s 1).2 = 4 * (s 1).2 := by simpa using heq
    omega
  have h1 := hsteps 1
  rcases h1 with ⟨_, _, d1, ⟨_, _, hle1, _⟩, _⟩
  rw [hs1_zero] at hle1
  simp at hle1
  omega

theorem isDistinctGreedyDenom_pos : IsDistinctGreedyDenom 1 3 [4] 1 4 7 := by
  refine ⟨by decide, ⟨2, rfl⟩, by decide, by decide, fun e he hnot hle => ?_⟩
  rcases he with ⟨t, rfl⟩
  have hne4 : 3 * t + 1 ≠ 4 := fun h => hnot (by simp [h])
  omega
theorem isDistinctGreedyDenom_neg : ¬ IsDistinctGreedyDenom 1 3 [4] 1 4 4 := by
  rintro ⟨_, _, hnot, _, _⟩
  exact hnot (by decide)
theorem isDistinctGreedyDenom_zero_q_neg : ¬ IsDistinctGreedyDenom 1 3 [] 1 0 1 := by
  rintro ⟨hq, _, _, _, _⟩
  omega

theorem distinctGreedyNeverStops_pos : DistinctGreedyNeverStops 1 3 1 77 :=
  one_seventy_seventh_counterexample.1
theorem distinctGreedyNeverStops_neg : ¬ DistinctGreedyNeverStops 1 3 1 4 := by
  rintro ⟨s, D, hs0, _, hsteps⟩
  have h0 := hsteps 0
  rw [hs0] at h0
  rcases h0 with ⟨h1pos, hd, heq⟩
  have hd_eq : D 0 = 4 := by
    have hge4 : 4 ≤ D 0 := by
      have := hd.2.2.2.1
      omega
    have hle4 : D 0 ≤ 4 := hd.2.2.2.2 4 ⟨1, rfl⟩ (by simp) (by decide)
    omega
  rw [hd_eq] at heq
  have hs1_zero : (s 1).1 = 0 := by
    have hmul : (s 1).1 * 16 + 4 * (s 1).2 = 4 * (s 1).2 := by simpa using heq
    omega
  have h1 := hsteps 1
  rcases h1 with ⟨_, ⟨_, _, _, hle1, _⟩, _⟩
  rw [hs1_zero] at hle1
  simp only [Nat.zero_mul] at hle1
  simp only [Nat.zero_add] at h1pos
  omega

theorem unitSum_pos : unitSum [7, 34, 238] = (9996, 56644) := by decide
theorem unitSum_neg : unitSum [7, 34] ≠ (1, 1) := by decide
theorem unitSum_zero_entry : (unitSum [0]).2 = 0 := by decide

theorem isDistinctUnitFractionSum_pos : IsDistinctUnitFractionSum 1 3 3 17 [7, 34, 238] := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨⟨2, rfl⟩, by decide⟩
  · exact ⟨⟨11, rfl⟩, by decide⟩
  · exact ⟨⟨79, rfl⟩, by decide⟩
theorem isDistinctUnitFractionSum_neg : ¬ IsDistinctUnitFractionSum 1 3 1 2 [4, 4] := by
  rintro ⟨hnodup, _, _, _⟩
  exact absurd hnodup (by decide)

theorem trapResidues_pos : trapResidues.length = 22 := by decide
theorem trapResidues_neg : 17 ∉ trapResidues := by decide

theorem inTrap_pos : InTrap 77 := ⟨0, 77, rfl, by decide⟩
theorem inTrap_neg : ¬ InTrap 17 := by
  rw [inTrap_iff_mod]; decide

theorem trap57Residues_pos : trap57Residues.length = 2 := by decide
theorem trap57Residues_neg : 31 ∉ trap57Residues := by decide

theorem inTrap57_pos : InTrap57 5254 := ⟨0, 5254, rfl, by decide⟩
theorem inTrap57_neg : ¬ InTrap57 31 := by
  rw [inTrap57_iff_mod]; decide

theorem congrMod_pos : CongrMod 3 10 1 := ⟨0, 3, rfl⟩
theorem congrMod_neg : ¬ CongrMod 3 10 2 := by
  rw [congrMod_iff_mod_eq]; decide

theorem isLowestTerms_pos : IsLowestTerms (6, 34) 3 17 := by
  refine ⟨by decide, by decide, by decide, by decide⟩
theorem isLowestTerms_neg : ¬ IsLowestTerms (6, 34) 6 34 := by
  rintro ⟨_, _, _, hgcd⟩
  exact absurd hgcd (by decide)

/-! ### Leading-binder hypothesis-satisfiability witnesses (nine top-level quantified theorems) -/

theorem inTrap_iff_prime_powers_nonvacuous : ∃ _ : Nat, True :=
  ⟨77, trivial⟩

theorem greedy_never_stops_implies_distinct_nonvacuous :
    ∃ (c k p q : Nat) (_ : 0 < c) (_ : 0 < k) (_ : 0 < q) (_ : c * p < q) (_ : k * p ≤ q), True :=
  ⟨1, 3, 1, 77, by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem trap_six_step_staircase_nonvacuous :
    ∃ (Q : Nat) (_ : InTrap Q), True :=
  ⟨77, inTrap_pos, trivial⟩

theorem inTrap_never_stops_nonvacuous :
    ∃ (Q : Nat) (_ : InTrap Q), True :=
  ⟨77, inTrap_pos, trivial⟩

theorem inTrap57_never_stops_nonvacuous :
    ∃ (Q : Nat) (_ : InTrap57 Q), True :=
  ⟨5254, inTrap57_pos, trivial⟩

theorem stopping_term_count_mod_three_nonvacuous :
    ∃ (p q : Nat) (ds : List Nat) (_ : IsDistinctUnitFractionSum 1 3 p q ds), True :=
  ⟨3, 17, [7, 34, 238], isDistinctUnitFractionSum_pos, trivial⟩

theorem trap57_seven_step_staircase_nonvacuous :
    ∃ (Q : Nat) (_ : InTrap57 Q), True :=
  ⟨5254, inTrap57_pos, trivial⟩

theorem one_mod_three_first_four_steps_nonvacuous :
    ∃ (c Q : Nat) (_ : 0 < c) (_ : Q + 1 = 6 * c), True :=
  ⟨1, 5, by decide, rfl, trivial⟩

theorem one_mod_three_step4_mod_five_nonvacuous :
    ∃ (c Q : Nat) (_ : 0 < c) (_ : Q + 1 = 6 * c), True :=
  ⟨1, 5, by decide, rfl, trivial⟩

end GreedyEgyptianOneModThree
