/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GreedyEgyptianOneModThree.Core

/-!
# Companion `5 mod 7` trap modulo `5439` and witness `2/31`

Proves the pure-kernel algebraic 7-step cycle on `InTrap57` (`{5254, 5401} mod 5439`,
`5439 = 3 · 49 · 37`) yielding `trap57_seven_step_staircase` and `inTrap57_never_stops`,
and the 6-step symbolic entry from `2/31` into the mid-cycle invariant `InMid57` plus
an 8-term distinct `5 mod 7` unit-fraction representation yielding
`two_thirty_firsts_five_mod_seven_counterexample`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace GreedyEgyptianOneModThree

private theorem trap57Residues_lt : ∀ r ∈ trap57Residues, r < 5439 := by decide

/-- `InTrap57 Q` is equivalent to `Q % 5439 ∈ trap57Residues`. -/
theorem inTrap57_iff_mod (Q : Nat) : InTrap57 Q ↔ Q % 5439 ∈ trap57Residues := by
  constructor
  · rintro ⟨t, r, rfl, hr⟩
    have hlt := trap57Residues_lt r hr
    have hmod : (5439 * t + r) % 5439 = r := by omega
    rwa [hmod]
  · intro h
    refine ⟨Q / 5439, Q % 5439, ?_, h⟩
    have hdiv := Nat.div_add_mod Q 5439
    omega

/-- Prime-power characterization of `InTrap57`: `Q ≡ 1 (mod 3)`, `Q ≡ 11 (mod 49)`,
and `Q ≡ 0` or `36 (mod 37)`. -/
theorem inTrap57_iff_mods (Q : Nat) :
    InTrap57 Q ↔ Q % 3 = 1 ∧ Q % 49 = 11 ∧ (Q % 37 = 0 ∨ Q % 37 = 36) := by
  rw [inTrap57_iff_mod]
  simp only [trap57Residues, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Every `Q` in `InTrap57` satisfies `5254 ≤ Q`. -/
theorem inTrap57_ge_5254 {Q : Nat} (hQ : InTrap57 Q) : 5254 ≤ Q := by
  rcases hQ with ⟨t, r, rfl, hr⟩
  simp only [trap57Residues, List.mem_cons, List.not_mem_nil, or_false] at hr
  omega

/-- Mid-cycle invariant reached after step 1 of `InTrap57` AND after step 6 from `2/31`. -/
def InMid57 (Q1 : Nat) : Prop :=
  0 < Q1 ∧ Q1 % 2 = 0 ∧ Q1 % 9 = 2 ∧ Q1 % 49 = 34 ∧ Q1 % 37 = 0

/-- Step 1 of the `5 mod 7` trap cycle: `1/Q -> 1/(Q*(Q+1))`. -/
def f1D (Q : Nat) : Nat := Q + 1
def f1Q (Q : Nat) : Nat := Q * f1D Q

/-- Steps 2..7 from any `Q1` satisfying `InMid57 Q1`. -/
def f2D (Q1 : Nat) : Nat := Q1 + 6
def f2Q (Q1 : Nat) : Nat := (Q1 / 2) * f2D Q1
def f3M (Q1 : Nat) : Nat := (f2Q Q1 + 1) / 3
def f3D (Q1 : Nat) : Nat := f3M Q1 + 2
def f3Q (Q1 : Nat) : Nat := f2Q Q1 * f3D Q1
def f4M (Q1 : Nat) : Nat := (f3Q Q1 + 2) / 7
def f4D (Q1 : Nat) : Nat := f4M Q1 + 5
def f4Q (Q1 : Nat) : Nat := (f3Q Q1 / 37) * f4D Q1
def f5D (Q1 : Nat) : Nat := f4Q Q1 + 3
def f5Q (Q1 : Nat) : Nat := f4Q Q1 * f5D Q1
def f6M (Q1 : Nat) : Nat := (f5Q Q1 + 2) / 3
def f6D (Q1 : Nat) : Nat := f6M Q1 + 1
def f6Q (Q1 : Nat) : Nat := (f5Q Q1 * f6D Q1) / 5
def f7D (Q1 : Nat) : Nat := f6Q Q1 + 2
def f7Q (Q1 : Nat) : Nat := (f6Q Q1 * f7D Q1) / 2

private theorem div_mod_inv {x d inv M : Nat} (hd : d * (x / d) = x)
    (hinv : (d * inv) % M = 1) :
    (x / d) % M = ((x % M) * inv) % M := by
  calc
    (x / d) % M = ((x / d) * 1) % M := by simp
    _ = ((x / d) * ((d * inv) % M)) % M := by rw [hinv]
    _ = ((x / d) * (d * inv)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((d * (x / d)) * inv) % M := by
      have : (x / d) * (d * inv) = (d * (x / d)) * inv := by
        rw [← Nat.mul_assoc, Nat.mul_comm (x / d) d]
      rw [this]
    _ = (x * inv) % M := by rw [hd]
    _ = ((x % M) * inv) % M := by rw [Nat.mul_mod x inv M, Nat.mul_mod (x % M) inv M, Nat.mod_mod]

/-- For `InMid57 Q1`, this computes `f5Q Q1 % 5` from `r = Q1 % 5`. -/
def f5QMod5 (r : Nat) : Nat :=
  let q2 := ((r * 3) % 5 * (r + 6)) % 5
  let m3 := ((q2 + 1) * 2) % 5
  let q3 := (q2 * (m3 + 2)) % 5
  let m4 := ((q3 + 2) * 3) % 5
  let q4 := ((q3 * 3) % 5 * (m4 + 5)) % 5
  (q4 * (q4 + 3)) % 5

private theorem f5QMod5_zero : ∀ r : Fin 5, f5QMod5 r.val = 0 := by decide

private def m57_q2 (r : Nat) : Nat := ((r * 172) % 343 * (r + 6)) % 343
private def m57_m3 (r : Nat) : Nat := ((m57_q2 r + 1) * 229) % 343
private def m57_q3 (r : Nat) : Nat := (m57_q2 r * (m57_m3 r + 2)) % 343
private def m57_m4 (r : Nat) : Nat := ((m57_q3 r + 2) % 343) / 7
private def m57_q4 (r : Nat) : Nat := ((m57_q3 r * 102) % 49 * (m57_m4 r + 5)) % 49
private def m57_q5 (r : Nat) : Nat := (m57_q4 r * (m57_q4 r + 3)) % 49
private def m57_m6 (r : Nat) : Nat := ((m57_q5 r + 2) * 33) % 49
private def m57_q6 (r : Nat) : Nat := ((m57_q5 r * (m57_m6 r + 1)) % 49 * 10) % 49
private def m57_q7 (r : Nat) : Nat := ((m57_q6 r * (m57_q6 r + 2)) % 49 * 25) % 49

private theorem m57_checks (r : Nat) (hr : r < 343) (h49 : r % 49 = 34) :
    m57_m3 r % 7 = 3 ∧ (m57_q3 r + 2) % 7 = 0 ∧ m57_m4 r % 7 = 0 ∧
      m57_q4 r % 7 = 2 ∧ m57_m6 r % 7 = 4 ∧ m57_q6 r % 7 = 3 ∧ m57_q7 r = 11 := by
  have hcases : r = 34 ∨ r = 83 ∨ r = 132 ∨ r = 181 ∨ r = 230 ∨ r = 279 ∨ r = 328 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mod9_mul_succ_of_mod3 {n : Nat} (h : n % 3 = 1) : (n * (n + 1)) % 9 = 2 := by
  have h9 : n % 9 = 1 ∨ n % 9 = 4 ∨ n % 9 = 7 := by omega
  rw [Nat.mul_mod]
  rcases h9 with h9 | h9 | h9
  · have h1 : (n + 1) % 9 = 2 := by omega
    rw [h9, h1]
  · have h1 : (n + 1) % 9 = 5 := by omega
    rw [h9, h1]
  · have h1 : (n + 1) % 9 = 8 := by omega
    rw [h9, h1]

private theorem mod2_mul_succ (n : Nat) : (n * (n + 1)) % 2 = 0 := by
  rw [Nat.mul_mod]
  have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h2 with h2 | h2
  · simp [h2]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h2, h1]

private theorem mod49_mul_succ_11 {n : Nat} (h : n % 49 = 11) : (n * (n + 1)) % 49 = 34 := by
  rw [Nat.mul_mod, h]
  have h1 : (n + 1) % 49 = 12 := by omega
  rw [h1]

private theorem mod37_mul_succ_0_36 {n : Nat} (h : n % 37 = 0 ∨ n % 37 = 36) :
    (n * (n + 1)) % 37 = 0 := by
  rw [Nat.mul_mod]
  rcases h with h0 | h36
  · simp [h0]
  · have h1 : (n + 1) % 37 = 0 := by omega
    simp [h1]

private theorem mod7_of_mod49_11 {n : Nat} (h : n % 49 = 11) : (n + 1) % 7 = 5 := by omega

/-- Step 1 from `InTrap57 Q` lands in `InMid57 (f1Q Q)` via a valid `GreedyStep 5 7`. -/
theorem step1_57_of_inTrap57 {Q : Nat} (hQ : InTrap57 Q) :
    GreedyStep 5 7 (1, Q) (1, f1Q Q) ∧ InMid57 (f1Q Q) := by
  have hge := inTrap57_ge_5254 hQ
  have ⟨h3, h49, h37⟩ := (inTrap57_iff_mods Q).1 hQ
  have hQ_pos : 0 < Q := Nat.lt_of_lt_of_le (by decide) hge
  have hQ1_pos : 0 < f1Q Q := Nat.mul_pos hQ_pos (Nat.succ_pos Q)
  have hd1 : IsGreedyDenom 5 7 1 Q (f1D Q) :=
    isGreedyDenom_of_bounds hQ_pos (inProg_of_mod (mod7_of_mod49_11 h49))
      (by dsimp [f1D]; rw [Nat.one_mul]; exact Nat.le_succ Q)
      (by dsimp [f1D]; simp only [Nat.one_mul]; exact Nat.add_lt_add_left (by decide) Q)
  have hs1 : GreedyStep 5 7 (1, Q) (1, f1Q Q) :=
    greedyStep_of_div (g := 1) hQ_pos hQ1_pos hd1
      (by dsimp [f1D]; simp only [Nat.one_mul])
      (by rw [Nat.one_mul]; rfl)
  exact ⟨hs1, hQ1_pos, mod2_mul_succ Q, mod9_mul_succ_of_mod3 h3,
    mod49_mul_succ_11 h49, mod37_mul_succ_0_36 h37⟩

/-- Full 6-step algebraic data from any `Q1` satisfying `InMid57 Q1` to `InTrap57 (f7Q Q1)`. -/
structure Mid57Data (Q1 : Nat) where
  s2 : GreedyStep 5 7 (1, Q1) (3, f2Q Q1)
  s3 : GreedyStep 5 7 (3, f2Q Q1) (7, f3Q Q1)
  s4 : GreedyStep 5 7 (7, f3Q Q1) (1, f4Q Q1)
  s5 : GreedyStep 5 7 (1, f4Q Q1) (3, f5Q Q1)
  s6 : GreedyStep 5 7 (3, f5Q Q1) (1, f6Q Q1)
  s7 : GreedyStep 5 7 (1, f6Q Q1) (1, f7Q Q1)
  lt1 : IsLowestTerms (1, Q1) 1 Q1
  lt2 : IsLowestTerms (3, f2Q Q1) 3 (f2Q Q1)
  lt3 : IsLowestTerms (7, f3Q Q1) 7 (f3Q Q1)
  lt4 : IsLowestTerms (1, f4Q Q1) 1 (f4Q Q1)
  lt5 : IsLowestTerms (3, f5Q Q1) 3 (f5Q Q1)
  lt6 : IsLowestTerms (1, f6Q Q1) 1 (f6Q Q1)
  next_trap : InTrap57 (f7Q Q1)

private theorem mod9_q3_cases {q2 m3 q3 : Nat} (hq2_9 : q2 % 9 = 8) (hm3 : m3 = (q2 + 1) / 3)
    (hq3 : q3 = q2 * (m3 + 2)) :
    3 * m3 = q2 + 1 ∧ (q3 % 9 = 1 ∨ q3 % 9 = 4 ∨ q3 % 9 = 7) := by
  have h3m3 : 3 * m3 = q2 + 1 := by rw [hm3]; omega
  have hm3_3 : m3 % 3 = 0 := by omega
  have hm3_9 : m3 % 9 = 0 ∨ m3 % 9 = 3 ∨ m3 % 9 = 6 := by omega
  refine ⟨h3m3, ?_⟩
  rw [hq3, Nat.mul_mod, hq2_9]
  rcases hm3_9 with h | h | h
  · have h1 : (m3 + 2) % 9 = 2 := by omega
    rw [h1]; right; right; rfl
  · have h1 : (m3 + 2) % 9 = 5 := by omega
    rw [h1]; right; left; rfl
  · have h1 : (m3 + 2) % 9 = 8 := by omega
    rw [h1]; left; rfl

private theorem mod9_of_7m {q m : Nat} (h7m : 7 * m = q + 2) :
    (q % 9 = 1 → m % 9 = 3) ∧ (q % 9 = 4 → m % 9 = 6) ∧ (q % 9 = 7 → m % 9 = 0) := by
  omega

private theorem mod9_q4_eq8 {q3 m4 q4 : Nat} (hq3_9 : q3 % 9 = 1 ∨ q3 % 9 = 4 ∨ q3 % 9 = 7)
    (h7m4 : 7 * m4 = q3 + 2) (h37div : 37 * (q3 / 37) = q3) (hq4 : q4 = (q3 / 37) * (m4 + 5)) :
    q4 % 9 = 8 := by
  have h37_9 : (q3 / 37) % 9 = q3 % 9 := by
    have h := congrArg (· % 9) h37div
    rw [Nat.mul_mod] at h
    simpa using h
  have hm := mod9_of_7m h7m4
  rw [hq4, Nat.mul_mod, h37_9]
  rcases hq3_9 with h | h | h
  · have h1 : (m4 + 5) % 9 = 8 := by rw [Nat.add_mod, hm.1 h]
    rw [h, h1]
  · have h1 : (m4 + 5) % 9 = 2 := by rw [Nat.add_mod, hm.2.1 h]
    rw [h, h1]
  · have h1 : (m4 + 5) % 9 = 5 := by rw [Nat.add_mod, hm.2.2 h]
    rw [h, h1]

private theorem mod3_q7_eq1 {q5 m6 q6 q7 : Nat} (hq5_9 : q5 % 9 = 7)
    (h3m6 : 3 * m6 = q5 + 2) (h5div : 5 * q6 = q5 * (m6 + 1))
    (h2div7 : 2 * q7 = q6 * (q6 + 2)) : q7 % 3 = 1 := by
  have hq5_3 : q5 % 3 = 1 := by omega
  have hm6_3 : m6 % 3 = 0 := by omega
  have hd6_3 : (m6 + 1) % 3 = 1 := by omega
  have hq6_3 : q6 % 3 = 2 := by
    have : (q5 * (m6 + 1)) % 3 = 1 := by rw [Nat.mul_mod, hq5_3, hd6_3]
    omega
  have hd7_3 : (q6 + 2) % 3 = 1 := by omega
  have : (q6 * (q6 + 2)) % 3 = 2 := by rw [Nat.mul_mod, hq6_3, hd7_3]
  omega

private theorem mod37_d4_zero {q3 m4 : Nat} (hq3_37 : q3 % 37 = 0) (h7m4 : 7 * m4 = q3 + 2) :
    (m4 + 5) % 37 = 0 := by omega

private theorem div_exact_of_mod_zero {d x : Nat} (h : x % d = 0) : d * (x / d) = x := by
  have hdiv := Nat.div_add_mod x d
  rw [h, Nat.add_zero] at hdiv
  exact hdiv

private theorem div7_mod49 (x : Nat) : (x / 7) % 49 = (x % 343) / 7 := by omega

private theorem add_mod_left (a b m : Nat) : (a + b) % m = (a % m + b) % m := by
  rw [Nat.add_mod a b m, Nat.add_mod (a % m) b m, Nat.mod_mod]

private theorem mul_add_mod' {a b c M r1 r2 : Nat} (h1 : a % M = r1) (h2 : b % M = r2) :
    (a * (b + c)) % M = (r1 * (r2 + c)) % M := by
  have hr1 : r1 % M = r1 := by rw [← h1, Nat.mod_mod]
  have hr2 : r2 % M = r2 := by rw [← h2, Nat.mod_mod]
  rw [Nat.mul_mod a (b + c) M, Nat.mul_mod r1 (r2 + c) M,
    Nat.add_mod b c M, Nat.add_mod r2 c M, h1, h2, hr1, hr2]

private theorem add_mul_mod' {a c k M r : Nat} (h : a % M = r) :
    ((a + c) % M * k) % M = ((r + c) * k) % M := by
  have hr : r % M = r := by rw [← h, Nat.mod_mod]
  rw [Nat.mul_mod ((a + c) % M) k M, Nat.mod_mod, Nat.mul_mod (r + c) k M,
    Nat.add_mod a c M, Nat.add_mod r c M, h, hr]

private theorem mul_mod_eq_zero_left {a b m : Nat} (h : a % m = 0) : (a * b) % m = 0 := by
  rw [Nat.mul_mod, h]; simp

private theorem mul_mod_eq_zero_right {a b m : Nat} (h : b % m = 0) : (a * b) % m = 0 := by
  rw [Nat.mul_mod, h]; simp

private theorem div_mod_zero_of_coprime {a b m : Nat} (h : a * b % m = 0)
    (hm : a % m = 1 ∨ (a = 2 ∧ m = 37) ∨ (a = 5 ∧ m = 37) ∨ (a = 5 ∧ m = 2)) :
    b % m = 0 := by
  rcases hm with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Nat.mul_mod, h1] at h; simpa using h
  · omega
  · omega
  · omega

/-- Flat modular helper for steps 2..7 (avoids nested unfolding of `f*Q`). -/
private theorem mid57_alg
    {q1 q2 m3 q3 m4 q4 q5 m6 q6 q7 : Nat}
    (h2 : q1 % 2 = 0) (h9 : q1 % 9 = 2) (h49 : q1 % 49 = 34) (h37 : q1 % 37 = 0)
    (hq2 : q2 = (q1 / 2) * (q1 + 6))
    (hm3 : m3 = (q2 + 1) / 3)
    (hq3 : q3 = q2 * (m3 + 2))
    (hm4 : m4 = (q3 + 2) / 7)
    (hq4 : q4 = (q3 / 37) * (m4 + 5))
    (hq5 : q5 = q4 * (q4 + 3))
    (hm6 : m6 = (q5 + 2) / 3)
    (hq6 : q6 = (q5 * (m6 + 1)) / 5)
    (hq7 : q7 = (q6 * (q6 + 2)) / 2) :
    (2 * (q1 / 2) = q1 ∧ 3 * m3 = q2 + 1 ∧ 7 * m4 = q3 + 2 ∧ 37 * (q3 / 37) = q3 ∧
      3 * m6 = q5 + 2 ∧ 5 * q6 = q5 * (m6 + 1) ∧ 2 * q7 = q6 * (q6 + 2)) ∧
    (m3 % 7 = 3 ∧ m4 % 7 = 0 ∧ q4 % 7 = 2 ∧ m6 % 7 = 4 ∧ q6 % 7 = 3) ∧
    (q7 % 3 = 1 ∧ q7 % 49 = 11 ∧ q7 % 37 = 0) := by
  have h2div : 2 * (q1 / 2) = q1 := div_exact_of_mod_zero h2
  -- Mod 9 / mod 3 chain
  have hq1_half_9 : (q1 / 2) % 9 = 1 := by
    have := div_mod_inv (x := q1) (d := 2) (inv := 5) (M := 9) h2div (by decide)
    rw [h9] at this; simpa using this
  have hq2_9 : q2 % 9 = 8 := by
    rw [hq2, Nat.mul_mod, hq1_half_9, Nat.add_mod, h9]
  have ⟨h3m3, hq3_9_cases⟩ := mod9_q3_cases hq2_9 hm3 hq3
  -- Mod 343 / 49 / 7 chain via compact named step functions (no zeta blowup)
  have ⟨hm3_7_c, hq3p2_7_c, hm4_7_c, hq4_7_c, hm6_7_c, hq6_7_c, hq7_49_c⟩ :=
    m57_checks (q1 % 343) (Nat.mod_lt q1 (by decide))
      (by rw [Nat.mod_mod_of_dvd q1 (by decide)]; exact h49)
  have hq2_343 : q2 % 343 = m57_q2 (q1 % 343) := by
    have hhalf := div_mod_inv (x := q1) (d := 2) (inv := 172) (M := 343) h2div (by decide)
    dsimp [m57_q2]
    rw [hq2]; exact mul_add_mod' hhalf rfl
  have hm3_343 : m3 % 343 = m57_m3 (q1 % 343) := by
    have hdiv := div_mod_inv (x := q2 + 1) (d := 3) (inv := 229) (M := 343)
      (by rw [← hm3]; exact h3m3) (by decide)
    rw [← hm3] at hdiv
    dsimp [m57_m3]
    rw [hdiv]; exact add_mul_mod' hq2_343
  have hq3_343 : q3 % 343 = m57_q3 (q1 % 343) := by
    dsimp [m57_q3]
    rw [hq3]; exact mul_add_mod' hq2_343 hm3_343
  have hm3_7 : m3 % 7 = 3 := by
    rw [← Nat.mod_mod_of_dvd m3 (by decide : 7 ∣ 343), hm3_343]; exact hm3_7_c
  have hq3p2_7 : (q3 + 2) % 7 = 0 := by
    rw [← Nat.mod_mod_of_dvd (q3 + 2) (by decide : 7 ∣ 343), add_mod_left q3 2 343, hq3_343,
      Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 343)]
    exact hq3p2_7_c
  have h7m4 : 7 * m4 = q3 + 2 := by rw [hm4]; exact div_exact_of_mod_zero hq3p2_7
  have hm4_49 : m4 % 49 = m57_m4 (q1 % 343) := by
    dsimp [m57_m4]
    rw [hm4, div7_mod49, add_mod_left q3 2 343, hq3_343]
  have hm4_7 : m4 % 7 = 0 := by
    rw [← Nat.mod_mod_of_dvd m4 (by decide : 7 ∣ 49), hm4_49]; exact hm4_7_c
  -- Mod 37 chain
  have hq1_half_37 : (q1 / 2) % 37 = 0 :=
    div_mod_zero_of_coprime (by rw [h2div]; exact h37) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hq2_37 : q2 % 37 = 0 := by rw [hq2]; exact mul_mod_eq_zero_left hq1_half_37
  have hq3_37 : q3 % 37 = 0 := by rw [hq3]; exact mul_mod_eq_zero_left hq2_37
  have h37div : 37 * (q3 / 37) = q3 := div_exact_of_mod_zero hq3_37
  have hd4_37 : (m4 + 5) % 37 = 0 := mod37_d4_zero hq3_37 h7m4
  have hq4_37 : q4 % 37 = 0 := by rw [hq4]; exact mul_mod_eq_zero_right hd4_37
  -- Complete mod-9 chain
  have hq4_9 : q4 % 9 = 8 := mod9_q4_eq8 hq3_9_cases h7m4 h37div hq4
  have hq5_9 : q5 % 9 = 7 := by
    rw [hq5, Nat.mul_mod, hq4_9, Nat.add_mod, hq4_9]
  have h3m6 : 3 * m6 = q5 + 2 := by
    rw [hm6]
    have hq5p2_3 : (q5 + 2) % 3 = 0 := by
      have : (q5 + 2) % 9 = 0 := by rw [Nat.add_mod, hq5_9]
      have h39 : (q5 + 2) % 9 % 3 = (q5 + 2) % 3 := Nat.mod_mod_of_dvd _ (by decide)
      rw [← h39, this]
    exact div_exact_of_mod_zero hq5p2_3
  -- Mod 5 chain
  have hq5_5 : q5 % 5 = 0 := by
    have hq2_5 : q2 % 5 = ((q1 % 5 * 3) % 5 * (q1 % 5 + 6)) % 5 := by
      have hhalf := div_mod_inv (x := q1) (d := 2) (inv := 3) (M := 5) h2div (by decide)
      rw [hq2]; exact mul_add_mod' hhalf rfl
    have hm3_5 : m3 % 5 = ((q2 % 5 + 1) * 2) % 5 := by
      have hdiv := div_mod_inv (x := q2 + 1) (d := 3) (inv := 2) (M := 5)
        (by rw [← hm3]; exact h3m3) (by decide)
      rw [← hm3] at hdiv
      rw [hdiv]; exact add_mul_mod' rfl
    have hq3_5 : q3 % 5 = (q2 % 5 * (m3 % 5 + 2)) % 5 := by
      rw [hq3]; exact mul_add_mod' rfl rfl
    have hm4_5 : m4 % 5 = ((q3 % 5 + 2) * 3) % 5 := by
      have hdiv := div_mod_inv (x := q3 + 2) (d := 7) (inv := 3) (M := 5)
        (by rw [← hm4]; exact h7m4) (by decide)
      rw [← hm4] at hdiv
      rw [hdiv]; exact add_mul_mod' rfl
    have hq4_5 : q4 % 5 = ((q3 % 5 * 3) % 5 * (m4 % 5 + 5)) % 5 := by
      have h37_5 := div_mod_inv (x := q3) (d := 37) (inv := 3) (M := 5) h37div (by decide)
      rw [hq4]; exact mul_add_mod' h37_5 rfl
    have hq5_5' : q5 % 5 = (q4 % 5 * (q4 % 5 + 3)) % 5 := by
      rw [hq5]; exact mul_add_mod' rfl rfl
    have heq : q5 % 5 = f5QMod5 (q1 % 5) := by
      dsimp [f5QMod5]; rw [hq5_5', hq4_5, hm4_5, hq3_5, hm3_5, hq2_5]
    rw [heq]; exact f5QMod5_zero ⟨q1 % 5, Nat.mod_lt q1 (by decide)⟩
  have h5div : 5 * q6 = q5 * (m6 + 1) := by
    rw [hq6]; exact div_exact_of_mod_zero (mul_mod_eq_zero_left hq5_5)
  -- Mod 2 chain
  have hq5_2 : q5 % 2 = 0 := by
    rw [hq5, Nat.mul_mod]
    have h : q4 % 2 = 0 ∨ q4 % 2 = 1 := Nat.mod_two_eq_zero_or_one q4
    rcases h with h | h
    · simp [h]
    · rw [Nat.add_mod, h]
  have hq6_2 : q6 % 2 = 0 :=
    div_mod_zero_of_coprime (by rw [h5div]; exact mul_mod_eq_zero_left hq5_2)
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have h2div7 : 2 * q7 = q6 * (q6 + 2) := by
    rw [hq7]; exact div_exact_of_mod_zero (mul_mod_eq_zero_left hq6_2)
  -- Finish mod 49 chain via compact named step functions
  have hq4_49 : q4 % 49 = m57_q4 (q1 % 343) := by
    have h37_343 := div_mod_inv (x := q3) (d := 37) (inv := 102) (M := 343) h37div (by decide)
    have h37_49 : (q3 / 37) % 49 = (m57_q3 (q1 % 343) * 102) % 49 := by
      rw [← Nat.mod_mod_of_dvd (q3 / 37) (by decide : 49 ∣ 343), h37_343, hq3_343,
        Nat.mod_mod_of_dvd _ (by decide : 49 ∣ 343)]
    dsimp [m57_q4]
    rw [hq4]; exact mul_add_mod' h37_49 hm4_49
  have hq5_49 : q5 % 49 = m57_q5 (q1 % 343) := by
    dsimp [m57_q5]
    rw [hq5]; exact mul_add_mod' hq4_49 hq4_49
  have hm6_49 : m6 % 49 = m57_m6 (q1 % 343) := by
    have hdiv := div_mod_inv (x := q5 + 2) (d := 3) (inv := 33) (M := 49)
      (by rw [← hm6]; exact h3m6) (by decide)
    rw [← hm6] at hdiv
    dsimp [m57_m6]
    rw [hdiv]; exact add_mul_mod' hq5_49
  have hq6_49 : q6 % 49 = m57_q6 (q1 % 343) := by
    have hdiv := div_mod_inv (x := q5 * (m6 + 1)) (d := 5) (inv := 10) (M := 49)
      (by rw [← hq6]; exact h5div) (by decide)
    rw [← hq6] at hdiv
    have h2 : (q5 * (m6 + 1)) % 49 = (m57_q5 (q1 % 343) * (m57_m6 (q1 % 343) + 1)) % 49 :=
      mul_add_mod' hq5_49 hm6_49
    dsimp [m57_q6]
    rwa [h2] at hdiv
  have hq7_49_eq : q7 % 49 = m57_q7 (q1 % 343) := by
    have hdiv := div_mod_inv (x := q6 * (q6 + 2)) (d := 2) (inv := 25) (M := 49)
      (by rw [← hq7]; exact h2div7) (by decide)
    rw [← hq7] at hdiv
    have h2 : (q6 * (q6 + 2)) % 49 = (m57_q6 (q1 % 343) * (m57_q6 (q1 % 343) + 2)) % 49 :=
      mul_add_mod' hq6_49 hq6_49
    dsimp [m57_q7]
    rwa [h2] at hdiv
  have hq4_7 : q4 % 7 = 2 := by
    rw [← Nat.mod_mod_of_dvd q4 (by decide : 7 ∣ 49), hq4_49]; exact hq4_7_c
  have hm6_7 : m6 % 7 = 4 := by
    rw [← Nat.mod_mod_of_dvd m6 (by decide : 7 ∣ 49), hm6_49]; exact hm6_7_c
  have hq6_7 : q6 % 7 = 3 := by
    rw [← Nat.mod_mod_of_dvd q6 (by decide : 7 ∣ 49), hq6_49]; exact hq6_7_c
  have hq7_49 : q7 % 49 = 11 := by rw [hq7_49_eq]; exact hq7_49_c
  have hq7_3 : q7 % 3 = 1 := mod3_q7_eq1 hq5_9 h3m6 h5div h2div7
  have hq7_37 : q7 % 37 = 0 := by
    have hq5_37 : q5 % 37 = 0 := by rw [hq5]; exact mul_mod_eq_zero_left hq4_37
    have hq6_37 : q6 % 37 = 0 :=
      div_mod_zero_of_coprime (by rw [h5div]; exact mul_mod_eq_zero_left hq5_37)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    exact div_mod_zero_of_coprime (by rw [h2div7]; exact mul_mod_eq_zero_left hq6_37)
      (Or.inr (Or.inl ⟨rfl, rfl⟩))
  exact ⟨⟨h2div, h3m3, h7m4, h37div, h3m6, h5div, h2div7⟩,
    ⟨hm3_7, hm4_7, hq4_7, hm6_7, hq6_7⟩,
    ⟨hq7_3, hq7_49, hq7_37⟩⟩

private theorem pos_of_mul_div {d x y : Nat} (hd : d * y = x) (hx : 0 < x) : 0 < y := by
  by_cases hy : y = 0
  · subst hy; simp at hd; omega
  · omega

private theorem greedyDenom57_unit {q s : Nat} (hq : 0 < q) (hs : s < 7) (hmod : (q + s) % 7 = 5) :
    IsGreedyDenom 5 7 1 q (q + s) :=
  isGreedyDenom_of_bounds hq (inProg_of_mod hmod) (by omega) (by omega)

private theorem greedyDenom57_linear {p q m r s : Nat} (hq : 0 < q) (hm : p * m = q + r)
    (hmod : (m + s) % 7 = 5) (hr : r + p * s < p * 7) :
    IsGreedyDenom 5 7 p q (m + s) := by
  have hmul : p * (m + s) = p * m + p * s := Nat.mul_add p m s
  exact isGreedyDenom_of_bounds hq (inProg_of_mod hmod) (by omega) (by omega)

private theorem gcd_three_of_mul_eq_add_one {m q : Nat} (h : 3 * m = q + 1) :
    Nat.gcd 3 q = 1 := by
  have hmod : q % 3 = 2 := by omega
  rw [Nat.gcd_rec, hmod]; decide

private theorem gcd_seven_of_mul_eq_add_two {m q : Nat} (h : 7 * m = q + 2) :
    Nat.gcd 7 q = 1 := by
  have hmod : q % 7 = 5 := by omega
  rw [Nat.gcd_rec, hmod]; decide

private theorem gcd_three_of_mul_eq_add_two {m q : Nat} (h : 3 * m = q + 2) :
    Nat.gcd 3 q = 1 := by
  have hmod : q % 3 = 1 := by omega
  rw [Nat.gcd_rec, hmod]; decide

/-- Steps 2..7 from any `Q1` in `InMid57` execute cleanly and land on `f7Q Q1 ∈ InTrap57`. -/
theorem steps2_to_7_of_inMid57 {Q1 : Nat} (hM : InMid57 Q1) : Mid57Data Q1 := by
  rcases hM with ⟨hQ1_pos, h2, h9, h49, h37⟩
  have halg := mid57_alg (q1 := Q1) (q2 := f2Q Q1) (m3 := f3M Q1) (q3 := f3Q Q1)
    (m4 := f4M Q1) (q4 := f4Q Q1) (q5 := f5Q Q1) (m6 := f6M Q1) (q6 := f6Q Q1) (q7 := f7Q Q1)
    h2 h9 h49 h37 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rcases halg with ⟨⟨h2div, h3m3, h7m4, h37div, h3m6, h5div, h2div7⟩,
    ⟨hm3_7, hm4_7, hq4_7, hm6_7, hq6_7⟩, ⟨hq7_3, hq7_49, hq7_37⟩⟩
  have hq1_half_pos : 0 < Q1 / 2 := pos_of_mul_div h2div hQ1_pos
  have hq2_pos : 0 < f2Q Q1 := Nat.mul_pos hq1_half_pos (Nat.add_pos_right Q1 (by decide))
  have hq3_pos : 0 < f3Q Q1 := Nat.mul_pos hq2_pos (Nat.add_pos_right _ (by decide))
  have hq3_37_pos : 0 < f3Q Q1 / 37 := pos_of_mul_div h37div hq3_pos
  have hq4_pos : 0 < f4Q Q1 := Nat.mul_pos hq3_37_pos (Nat.add_pos_right _ (by decide))
  have hq5_pos : 0 < f5Q Q1 := Nat.mul_pos hq4_pos (Nat.add_pos_right _ (by decide))
  have hq6_pos : 0 < f6Q Q1 :=
    pos_of_mul_div h5div (Nat.mul_pos hq5_pos (Nat.succ_pos _))
  have hq7_pos : 0 < f7Q Q1 :=
    pos_of_mul_div h2div7 (Nat.mul_pos hq6_pos (Nat.add_pos_right _ (by decide)))
  have hq1_7 : (Q1 + 6) % 7 = 5 := by
    have : Q1 % 7 = 6 := by
      have := Nat.mod_mod_of_dvd Q1 (by decide : 7 ∣ 49)
      rw [h49] at this; exact this.symm
    rw [Nat.add_mod, this]
  have hd2 : IsGreedyDenom 5 7 1 Q1 (f2D Q1) := greedyDenom57_unit hQ1_pos (by decide) hq1_7
  have hd3 : IsGreedyDenom 5 7 3 (f2Q Q1) (f3D Q1) :=
    greedyDenom57_linear (r := 1) (s := 2) hq2_pos h3m3 (by rw [Nat.add_mod, hm3_7]) (by decide)
  have hd4 : IsGreedyDenom 5 7 7 (f3Q Q1) (f4D Q1) :=
    greedyDenom57_linear (r := 2) (s := 5) hq3_pos h7m4 (by rw [Nat.add_mod, hm4_7]) (by decide)
  have hd5 : IsGreedyDenom 5 7 1 (f4Q Q1) (f5D Q1) :=
    greedyDenom57_unit hq4_pos (by decide) (by rw [Nat.add_mod, hq4_7])
  have hd6 : IsGreedyDenom 5 7 3 (f5Q Q1) (f6D Q1) :=
    greedyDenom57_linear (r := 2) (s := 1) hq5_pos h3m6 (by rw [Nat.add_mod, hm6_7]) (by decide)
  have hd7 : IsGreedyDenom 5 7 1 (f6Q Q1) (f7D Q1) :=
    greedyDenom57_unit hq6_pos (by decide) (by rw [Nat.add_mod, hq6_7])
  have hden2 : Q1 * f2D Q1 = 2 * f2Q Q1 := by
    calc
      Q1 * f2D Q1 = (2 * (Q1 / 2)) * f2D Q1 := by rw [h2div]
      _ = 2 * ((Q1 / 2) * f2D Q1) := Nat.mul_assoc 2 (Q1 / 2) (f2D Q1)
  have hden4 : f3Q Q1 * f4D Q1 = 37 * f4Q Q1 := by
    calc
      f3Q Q1 * f4D Q1 = (37 * (f3Q Q1 / 37)) * f4D Q1 := by rw [h37div]
      _ = 37 * ((f3Q Q1 / 37) * f4D Q1) := Nat.mul_assoc 37 (f3Q Q1 / 37) (f4D Q1)
  have hlt1 : IsLowestTerms (1, Q1) 1 Q1 := ⟨hQ1_pos, hQ1_pos, rfl, Nat.gcd_one_left Q1⟩
  have hlt2 : IsLowestTerms (3, f2Q Q1) 3 (f2Q Q1) :=
    ⟨hq2_pos, hq2_pos, rfl, gcd_three_of_mul_eq_add_one h3m3⟩
  have hlt3 : IsLowestTerms (7, f3Q Q1) 7 (f3Q Q1) :=
    ⟨hq3_pos, hq3_pos, rfl, gcd_seven_of_mul_eq_add_two h7m4⟩
  have hlt4 : IsLowestTerms (1, f4Q Q1) 1 (f4Q Q1) := ⟨hq4_pos, hq4_pos, rfl, Nat.gcd_one_left _⟩
  have hlt5 : IsLowestTerms (3, f5Q Q1) 3 (f5Q Q1) :=
    ⟨hq5_pos, hq5_pos, rfl, gcd_three_of_mul_eq_add_two h3m6⟩
  have hlt6 : IsLowestTerms (1, f6Q Q1) 1 (f6Q Q1) := ⟨hq6_pos, hq6_pos, rfl, Nat.gcd_one_left _⟩
  exact
    { s2 := greedyStep_of_div (g := 2) hQ1_pos hq2_pos hd2
        (by dsimp [f2D]; simp only [Nat.one_mul]) hden2
      s3 := greedyStep_of_div (g := 1) hq2_pos hq3_pos hd3
        (by dsimp [f3D]; rw [Nat.mul_add, h3m3])
        (by rw [Nat.one_mul]; rfl)
      s4 := greedyStep_of_div (g := 37) hq3_pos hq4_pos hd4
        (by dsimp [f4D]; rw [Nat.mul_add, h7m4])
        hden4
      s5 := greedyStep_of_div (g := 1) hq4_pos hq5_pos hd5
        (by dsimp [f5D]; simp only [Nat.one_mul])
        (by rw [Nat.one_mul]; rfl)
      s6 := greedyStep_of_div (g := 5) hq5_pos hq6_pos hd6
        (by dsimp [f6D]; rw [Nat.mul_add, h3m6])
        h5div.symm
      s7 := greedyStep_of_div (g := 2) hq6_pos hq7_pos hd7
        (by dsimp [f7D]; simp only [Nat.one_mul]) h2div7.symm
      lt1 := hlt1, lt2 := hlt2, lt3 := hlt3, lt4 := hlt4, lt5 := hlt5, lt6 := hlt6
      next_trap := (inTrap57_iff_mods _).2 ⟨hq7_3, hq7_49, Or.inl hq7_37⟩ }

/-- Block `b` starting denominator for the 7-step `5 mod 7` trap cycle. -/
def trap57BlockQ (Q : Nat) : Nat → Nat
  | 0 => Q
  | b + 1 => f7Q (f1Q (trap57BlockQ Q b))

/-- Infinite 7-step orbit for the `5 mod 7` trap. -/
def trap57Orbit (Q : Nat) (n : Nat) : Nat × Nat :=
  let b := n / 7
  let q := trap57BlockQ Q b
  let q1 := f1Q q
  match n % 7 with
  | 0 => (1, q)
  | 1 => (1, q1)
  | 2 => (3, f2Q q1)
  | 3 => (7, f3Q q1)
  | 4 => (1, f4Q q1)
  | 5 => (3, f5Q q1)
  | _ => (1, f6Q q1)

theorem trap57BlockQ_inTrap57 {Q : Nat} (hQ : InTrap57 Q) (b : Nat) :
    InTrap57 (trap57BlockQ Q b) := by
  induction b with
  | zero => exact hQ
  | succ b ih =>
    have h1 := (step1_57_of_inTrap57 ih).2
    exact (steps2_to_7_of_inMid57 h1).next_trap

theorem trap57Orbit_step {Q : Nat} (hQ : InTrap57 Q) (n : Nat) :
    GreedyStep 5 7 (trap57Orbit Q n) (trap57Orbit Q (n + 1)) := by
  have hb := trap57BlockQ_inTrap57 hQ (n / 7)
  have ⟨hs1, hmid⟩ := step1_57_of_inTrap57 hb
  have hd := steps2_to_7_of_inMid57 hmid
  have hrem : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hrem with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · have hdiv : (n + 1) / 7 = n / 7 := by omega
    have hmod : (n + 1) % 7 = 1 := by omega
    simpa [trap57Orbit, h0, hdiv, hmod] using hs1
  · have hdiv : (n + 1) / 7 = n / 7 := by omega
    have hmod : (n + 1) % 7 = 2 := by omega
    simpa [trap57Orbit, h1, hdiv, hmod] using hd.s2
  · have hdiv : (n + 1) / 7 = n / 7 := by omega
    have hmod : (n + 1) % 7 = 3 := by omega
    simpa [trap57Orbit, h2, hdiv, hmod] using hd.s3
  · have hdiv : (n + 1) / 7 = n / 7 := by omega
    have hmod : (n + 1) % 7 = 4 := by omega
    simpa [trap57Orbit, h3, hdiv, hmod] using hd.s4
  · have hdiv : (n + 1) / 7 = n / 7 := by omega
    have hmod : (n + 1) % 7 = 5 := by omega
    simpa [trap57Orbit, h4, hdiv, hmod] using hd.s5
  · have hdiv : (n + 1) / 7 = n / 7 := by omega
    have hmod : (n + 1) % 7 = 6 := by omega
    simpa [trap57Orbit, h5, hdiv, hmod] using hd.s6
  · have hdiv : (n + 1) / 7 = n / 7 + 1 := by omega
    have hmod : (n + 1) % 7 = 0 := by omega
    simpa [trap57Orbit, trap57BlockQ, h6, hdiv, hmod] using hd.s7

/-- **Seven-phase periodic numerator staircase (`1, 1, 3, 7, 1, 3, 1`) and closure on `InTrap57`.** -/
theorem trap57_seven_step_staircase (Q : Nat) (hQ : InTrap57 Q) :
    ∃ s : Nat → Nat × Nat, s 0 = (1, Q) ∧ (∀ n : Nat, GreedyStep 5 7 (s n) (s (n + 1))) ∧
      ∀ b : Nat, ∃ q0 q1 q2 q3 q4 q5 q6 : Nat, InTrap57 q0 ∧
        IsLowestTerms (s (7 * b)) 1 q0 ∧ IsLowestTerms (s (7 * b + 1)) 1 q1 ∧
        IsLowestTerms (s (7 * b + 2)) 3 q2 ∧ IsLowestTerms (s (7 * b + 3)) 7 q3 ∧
        IsLowestTerms (s (7 * b + 4)) 1 q4 ∧ IsLowestTerms (s (7 * b + 5)) 3 q5 ∧
        IsLowestTerms (s (7 * b + 6)) 1 q6 := by
  refine ⟨trap57Orbit Q, by simp [trap57Orbit, trap57BlockQ], trap57Orbit_step hQ, fun b => ?_⟩
  let q := trap57BlockQ Q b
  have hqb : InTrap57 q := trap57BlockQ_inTrap57 hQ b
  have hq0_pos : 0 < q := Nat.lt_of_lt_of_le (by decide) (inTrap57_ge_5254 hqb)
  have hlt0 : IsLowestTerms (1, q) 1 q := ⟨hq0_pos, hq0_pos, rfl, Nat.gcd_one_left q⟩
  have hd := steps2_to_7_of_inMid57 (step1_57_of_inTrap57 hqb).2
  refine ⟨q, f1Q q, f2Q (f1Q q), f3Q (f1Q q), f4Q (f1Q q), f5Q (f1Q q), f6Q (f1Q q), hqb,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdiv : (7 * b) / 7 = b := by omega
    have hmod : (7 * b) % 7 = 0 := by omega
    simpa [trap57Orbit, hdiv, hmod] using hlt0
  · have hdiv : (7 * b + 1) / 7 = b := by omega
    have hmod : (7 * b + 1) % 7 = 1 := by omega
    simpa [trap57Orbit, hdiv, hmod] using hd.lt1
  · have hdiv : (7 * b + 2) / 7 = b := by omega
    have hmod : (7 * b + 2) % 7 = 2 := by omega
    simpa [trap57Orbit, hdiv, hmod] using hd.lt2
  · have hdiv : (7 * b + 3) / 7 = b := by omega
    have hmod : (7 * b + 3) % 7 = 3 := by omega
    simpa [trap57Orbit, hdiv, hmod] using hd.lt3
  · have hdiv : (7 * b + 4) / 7 = b := by omega
    have hmod : (7 * b + 4) % 7 = 4 := by omega
    simpa [trap57Orbit, hdiv, hmod] using hd.lt4
  · have hdiv : (7 * b + 5) / 7 = b := by omega
    have hmod : (7 * b + 5) % 7 = 5 := by omega
    simpa [trap57Orbit, hdiv, hmod] using hd.lt5
  · have hdiv : (7 * b + 6) / 7 = b := by omega
    have hmod : (7 * b + 6) % 7 = 6 := by omega
    simpa [trap57Orbit, hdiv, hmod] using hd.lt6

/-- **Companion `5 mod 7` trap invariant modulo `5439`.** -/
theorem inTrap57_never_stops (Q : Nat) (hQ : InTrap57 Q) :
    DistinctGreedyNeverStops 5 7 1 Q ∧ GreedyNeverStops 5 7 1 Q := by
  have hge := inTrap57_ge_5254 hQ
  have hmem : GreedyNeverStops 5 7 1 Q :=
    ⟨trap57Orbit Q, by simp [trap57Orbit, trap57BlockQ], trap57Orbit_step hQ⟩
  exact ⟨(greedy_never_stops_implies_distinct 5 7 1 Q (by decide) (by decide) (by omega)
    (by omega) (by omega)).2 hmem, hmem⟩

/-- For every `Q1` satisfying `InMid57 Q1`, the memoryless `5 mod 7` greedy algorithm
from `1/Q1` never terminates. -/
theorem inMid57_greedy_never_stops {Q1 : Nat} (hM : InMid57 Q1) :
    GreedyNeverStops 5 7 1 Q1 := by
  have hd := steps2_to_7_of_inMid57 hM
  exact greedy_never_stops_cons hd.s2
    (greedy_never_stops_cons hd.s3
      (greedy_never_stops_cons hd.s4
        (greedy_never_stops_cons hd.s5
          (greedy_never_stops_cons hd.s6
            (greedy_never_stops_cons hd.s7
              (inTrap57_never_stops _ hd.next_trap).2)))))

private def q5_231 : Nat := 49732493368880341118090
private def d6_231 : Nat := 16577497789626780372700
private def q6_231 : Nat := (q5_231 / 10) * d6_231

private theorem step_2_31_1 : GreedyStep 5 7 (2, 31) (7, 589) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨2, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_2_31_2 : GreedyStep 5 7 (7, 589) (34, 52421) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨12, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_2_31_3 : GreedyStep 5 7 (34, 52421) (109, 80990445) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨220, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_2_31_4 : GreedyStep 5 7 (109, 80990445) (29, 6686517145570) :=
  greedyStep_of_div (g := 9) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨106147, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_2_31_5 : GreedyStep 5 7 (29, 6686517145570) (3, q5_231) :=
  greedyStep_of_div (g := 31) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨32938508106, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_2_31_6 : GreedyStep 5 7 (3, q5_231) (1, q6_231) := by
  have hq5_pos : 0 < q5_231 := by decide
  have hq6_pos : 0 < q6_231 := Nat.mul_pos (by decide) (by decide)
  have hd6 : IsGreedyDenom 5 7 3 q5_231 d6_231 :=
    isGreedyDenom_of_bounds hq5_pos ⟨2368213969946682910385, by decide⟩
      (by decide) (by decide)
  have hnum : 3 * d6_231 = q5_231 + 10 * 1 := by decide
  have hden : q5_231 * d6_231 = 10 * q6_231 := by
    have h10 : q5_231 = 10 * (q5_231 / 10) := by decide
    dsimp [q6_231]
    calc
      q5_231 * d6_231 = (10 * (q5_231 / 10)) * d6_231 := by rw [← h10]
      _ = 10 * ((q5_231 / 10) * d6_231) := Nat.mul_assoc ..
  exact greedyStep_of_div (g := 10) hq5_pos hq6_pos hd6 hnum hden

private theorem inMid57_q6_231 : InMid57 q6_231 := by
  refine ⟨Nat.mul_pos (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · dsimp [q6_231]; rw [Nat.mul_mod]; decide
  · dsimp [q6_231]; rw [Nat.mul_mod]; decide
  · dsimp [q6_231]; rw [Nat.mul_mod]; decide
  · dsimp [q6_231]; rw [Nat.mul_mod]; decide

/-- **Witness `2/31` for `5 mod 7`: explicit 8-term distinct sum, yet greedy never terminates.** -/
theorem two_thirty_firsts_five_mod_seven_counterexample :
    DistinctGreedyNeverStops 5 7 2 31 ∧ GreedyNeverStops 5 7 2 31 ∧
      IsDistinctUnitFractionSum 5 7 2 31
        [33, 40, 152, 572, 1475, 4842, 868775, 3902652] := by
  have hmem : GreedyNeverStops 5 7 2 31 :=
    greedy_never_stops_cons step_2_31_1
      (greedy_never_stops_cons step_2_31_2
        (greedy_never_stops_cons step_2_31_3
          (greedy_never_stops_cons step_2_31_4
            (greedy_never_stops_cons step_2_31_5
              (greedy_never_stops_cons step_2_31_6
                (inMid57_greedy_never_stops inMid57_q6_231))))))
  have hdist : DistinctGreedyNeverStops 5 7 2 31 :=
    (greedy_never_stops_implies_distinct 5 7 2 31 (by decide) (by decide) (by decide)
      (by decide) (by decide)).2 hmem
  have hsum : IsDistinctUnitFractionSum 5 7 2 31
      [33, 40, 152, 572, 1475, 4842, 868775, 3902652] := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨4, rfl⟩, by decide⟩
    · exact ⟨⟨5, rfl⟩, by decide⟩
    · exact ⟨⟨21, rfl⟩, by decide⟩
    · exact ⟨⟨81, rfl⟩, by decide⟩
    · exact ⟨⟨210, rfl⟩, by decide⟩
    · exact ⟨⟨691, rfl⟩, by decide⟩
    · exact ⟨⟨124110, rfl⟩, by decide⟩
    · exact ⟨⟨557521, rfl⟩, by decide⟩
  exact ⟨hdist, hmem, hsum⟩

end GreedyEgyptianOneModThree
