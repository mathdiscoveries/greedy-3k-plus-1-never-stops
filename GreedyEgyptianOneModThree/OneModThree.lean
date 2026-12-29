/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GreedyEgyptianOneModThree.Core

/-!
# Six-step staircase for `1 mod 3` and `1 mod 6`

Proves the pure-kernel algebraic six-step staircase closure on all 22 trap classes
modulo `1050`, yielding `trap_six_step_staircase`, `inTrap_never_stops`,
witnesses `3/17`, `1/77`, and `1/119`, the `1 mod 6` corollary, the common
`1 mod 3`/`1 mod 6` orbit theorem, and the elementary single-step, four-step,
and modulo-`5` staircase lemmas.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace GreedyEgyptianOneModThree

/-- Step-1 denominator `Q + 2`. -/
def step1D (Q : Nat) : Nat := Q + 2
/-- Step-1 denominator product `Q * (Q + 2)`. -/
def step1Q (Q : Nat) : Nat := Q * step1D Q
/-- Step-2 ceiling quotient `(q1 + 1) / 2`. -/
def step2M (Q : Nat) : Nat := (step1Q Q + 1) / 2
/-- Step-2 denominator `m2 + 1`. -/
def step2D (Q : Nat) : Nat := step2M Q + 1
/-- Step-2 denominator product `q1 * d2`. -/
def step2Q (Q : Nat) : Nat := step1Q Q * step2D Q
/-- Step-3 ceiling quotient `(q2 + 1) / 3`. -/
def step3M (Q : Nat) : Nat := (step2Q Q + 1) / 3
/-- Step-3 denominator `m3 + 1`. -/
def step3D (Q : Nat) : Nat := step3M Q + 1
/-- Step-3 denominator product `q2 * d3`. -/
def step3Q (Q : Nat) : Nat := step2Q Q * step3D Q
/-- Step-4 ceiling quotient `(q3 + 1) / 4`. -/
def step4M (Q : Nat) : Nat := (step3Q Q + 1) / 4
/-- Step-4 denominator `m4 + 1`. -/
def step4D (Q : Nat) : Nat := step4M Q + 1
/-- Step-4 denominator product `q3 * d4`. -/
def step4Q (Q : Nat) : Nat := step3Q Q * step4D Q
/-- Step-5 ceiling quotient `(q4 + 1) / 5`. -/
def step5M (Q : Nat) : Nat := (step4Q Q + 1) / 5
/-- Step-5 denominator `m5 + 1`. -/
def step5D (Q : Nat) : Nat := step5M Q + 1
/-- Step-5 denominator product `q4 * d5`. -/
def step5Q (Q : Nat) : Nat := step4Q Q * step5D Q
/-- Step-6 ceiling quotient `(q5 + 1) / 6`. -/
def step6M (Q : Nat) : Nat := (step5Q Q + 1) / 6
/-- Step-6 denominator `m6 + 1`. -/
def step6D (Q : Nat) : Nat := step6M Q + 1
/-- Step-6 unreduced denominator product `q5 * d6`. -/
def step6Q (Q : Nat) : Nat := step5Q Q * step6D Q
/-- Next unit-fraction denominator `q6 / 7` after cancelling the factor `7`. -/
def nextTrapQ (Q : Nat) : Nat := step6Q Q / 7

private theorem step_succ_id {a m q : Nat} (h : q + 1 = (a + 1) * m) :
    q * (m + 1) + 1 = m * ((a + 1) * m + a) := by
  have h1 : (q + 1) * (m + 1) = q * (m + 1) + m + 1 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (q + 1) * (m + 1) = (a + 1) * m * (m + 1) := by rw [h]
  have h3 : (a + 1) * m * (m + 1) = m * ((a + 1) * m + a) + m := by
    calc
      (a + 1) * m * (m + 1) = (a + 1) * m * m + (a + 1) * m := Nat.mul_succ ((a + 1) * m) m
      _ = m * ((a + 1) * m) + (a * m + m) := by
        rw [Nat.mul_comm ((a + 1) * m) m, Nat.add_mul, Nat.one_mul]
      _ = m * ((a + 1) * m) + m * a + m := by rw [Nat.mul_comm a m, Nat.add_assoc]
      _ = m * ((a + 1) * m + a) + m := by rw [← Nat.mul_add]
  omega

private def n25_q1 (r : Nat) : Nat := (r * (r + 2)) % 125
private def n25_q2 (x : Nat) : Nat := (x * (((x + 1) * 63) % 125 + 1)) % 125
private def n25_q3 (x : Nat) : Nat := (x * (((x + 1) * 42) % 125 + 1)) % 125
private def n25_q4 (x : Nat) : Nat := (x * (((x + 1) * 94) % 125 + 1)) % 125
private def n25_q5 (x : Nat) : Nat := (x * (((x + 1) % 125) / 5 + 1)) % 25
private def n25_q6 (x : Nat) : Nat := (x * (((x + 1) * 21) % 25 + 1)) % 25
private def n25_qn (x : Nat) : Nat := (x * 18) % 25

private def qs1Residues : List Nat :=
  [8, 13, 23, 24, 33, 38, 48, 58, 63, 73, 83, 88, 98, 99, 108, 113, 123, 124]

private def qs2Residues : List Nat :=
  [4, 19, 24, 29, 44, 49, 54, 69, 74, 79, 94, 99, 104, 119, 124]

private def qs4Residues : List Nat :=
  [9, 14, 24, 34, 39, 49, 59, 64, 74, 84, 89, 99, 109, 114, 124]

private def qs5Residues : List Nat :=
  [1, 2, 4, 6, 7, 9, 11, 12, 14, 16, 17, 19, 21, 22, 24]

private def qs6Residues : List Nat :=
  [3, 8, 13, 18, 23, 24]

private theorem n25_step1 :
    ∀ k ∈ ([0, 1, 2, 3, 4] : List Nat), ∀ r0 ∈ s5Residues,
      n25_q1 (25 * k + r0) ∈ qs1Residues := by decide

private theorem n25_step2 : ∀ x ∈ qs1Residues, n25_q2 x ∈ qs2Residues := by decide
private theorem n25_step3 : ∀ x ∈ qs2Residues, n25_q3 x ∈ qs2Residues := by decide
private theorem n25_step4 : ∀ x ∈ qs2Residues, n25_q4 x ∈ qs4Residues := by decide
private theorem n25_step5 : ∀ x ∈ qs4Residues, n25_q5 x ∈ qs5Residues := by decide
private theorem n25_step6 : ∀ x ∈ qs5Residues, n25_q6 x ∈ qs6Residues := by decide
private theorem n25_step7 : ∀ x ∈ qs6Residues, n25_qn x ∈ s5Residues := by decide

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

private theorem s5_mod5 {r : Nat} (h : r ∈ s5Residues) :
    r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 4 := by
  have hall : ∀ x ∈ s5Residues, x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 4 := by decide
  exact hall r h

private theorem div_mod_by_inv {x d inv M : Nat} (hd : d * (x / d) = x)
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

private theorem gcd_of_mod_eq {a b r : Nat} (hr : b % a = r) (hg : Nat.gcd a r = 1) :
    Nat.gcd a b = 1 := by
  rw [Nat.gcd_rec, hr, Nat.gcd_comm]
  exact hg

/-- Full six-step algebraic data for any `Q` in `InTrap Q`. -/
structure SixStepData (Q : Nat) where
  hq0_pos : 0 < Q
  hq1_pos : 0 < step1Q Q
  hq2_pos : 0 < step2Q Q
  hq3_pos : 0 < step3Q Q
  hq4_pos : 0 < step4Q Q
  hq5_pos : 0 < step5Q Q
  hq6_pos : 0 < nextTrapQ Q
  s1_3 : GreedyStep 1 3 (1, Q) (2, step1Q Q)
  s2_3 : GreedyStep 1 3 (2, step1Q Q) (3, step2Q Q)
  s3_3 : GreedyStep 1 3 (3, step2Q Q) (4, step3Q Q)
  s4_3 : GreedyStep 1 3 (4, step3Q Q) (5, step4Q Q)
  s5_3 : GreedyStep 1 3 (5, step4Q Q) (6, step5Q Q)
  s6_3 : GreedyStep 1 3 (6, step5Q Q) (1, nextTrapQ Q)
  s1_6 : GreedyStep 1 6 (1, Q) (2, step1Q Q)
  s2_6 : GreedyStep 1 6 (2, step1Q Q) (3, step2Q Q)
  s3_6 : GreedyStep 1 6 (3, step2Q Q) (4, step3Q Q)
  s4_6 : GreedyStep 1 6 (4, step3Q Q) (5, step4Q Q)
  s5_6 : GreedyStep 1 6 (5, step4Q Q) (6, step5Q Q)
  s6_6 : GreedyStep 1 6 (6, step5Q Q) (1, nextTrapQ Q)
  lt0 : IsLowestTerms (1, Q) 1 Q
  lt1 : IsLowestTerms (2, step1Q Q) 2 (step1Q Q)
  lt2 : IsLowestTerms (3, step2Q Q) 3 (step2Q Q)
  lt3 : IsLowestTerms (4, step3Q Q) 4 (step3Q Q)
  lt4 : IsLowestTerms (5, step4Q Q) 5 (step4Q Q)
  lt5 : IsLowestTerms (6, step5Q Q) 6 (step5Q Q)
  next_trap : InTrap (nextTrapQ Q)

private theorem mod2_of_6m {q m : Nat} (h : 6 * m = q + 1) : q % 2 = 1 := by omega
private theorem mod3_of_6m {q m : Nat} (h : 6 * m = q + 1) : q % 3 = 2 := by omega
private theorem mod2_of_mul7 {n : Nat} (h : (7 * n) % 2 = 1) : n % 2 = 1 := by omega
private theorem mod3_of_mul7 {n : Nat} (h : (7 * n) % 3 = 2) : n % 3 = 2 := by omega
private theorem mod7_of_mul7_mod49 {n : Nat} (h : (7 * n) % 49 = 0) : n % 7 = 0 := by omega

private theorem split_mod_125 (Q : Nat) :
    Q % 125 = 25 * ((Q % 125) / 25) + Q % 25 ∧
      (Q % 125) / 25 ∈ ([0, 1, 2, 3, 4] : List Nat) := by
  have h1 : Q % 125 = 25 * ((Q % 125) / 25) + Q % 25 := by omega
  have h2 : (Q % 125) / 25 < 5 := by omega
  exact ⟨h1, by simp; omega⟩

private theorem div5_mod25 (x : Nat) : (x / 5) % 25 = (x % 125) / 5 := by omega

/-- Flat algebraic divisibility and mod-25 helper (avoids nested unfolding of `step*Q`). -/
private theorem sixStep_alg
    {Q q1 m2 q2 m3 q3 m4 q4 m5 q5 m6 q6 qn : Nat}
    (hQ2 : Q % 2 = 1) (hQ3 : Q % 3 = 2) (hQ7 : Q % 7 = 0 ∨ Q % 7 = 5)
    (hQ25 : Q % 25 ∈ s5Residues)
    (hq1 : q1 = Q * (Q + 2))
    (hm2 : m2 = (q1 + 1) / 2)
    (hq2 : q2 = q1 * (m2 + 1))
    (hm3 : m3 = (q2 + 1) / 3)
    (hq3 : q3 = q2 * (m3 + 1))
    (hm4 : m4 = (q3 + 1) / 4)
    (hq4 : q4 = q3 * (m4 + 1))
    (hm5 : m5 = (q4 + 1) / 5)
    (hq5 : q5 = q4 * (m5 + 1))
    (hm6 : m6 = (q5 + 1) / 6)
    (hq6 : q6 = q5 * (m6 + 1))
    (hqn : qn = q6 / 7) :
    (2 * m2 = q1 + 1 ∧ m2 % 6 = 0) ∧
    (3 * m3 = q2 + 1 ∧ m3 % 6 = 0) ∧
    (4 * m4 = q3 + 1 ∧ m4 % 6 = 0) ∧
    (5 * m5 = q4 + 1 ∧ m5 % 6 = 0) ∧
    (6 * m6 = q5 + 1 ∧ m6 % 6 = 0) ∧
    (7 * qn = q6 ∧ qn % 2 = 1 ∧ qn % 3 = 2 ∧ qn % 7 = 0 ∧ qn % 25 ∈ s5Residues) := by
  have hQ5 : Q % 5 = 1 ∨ Q % 5 = 2 ∨ Q % 5 = 4 := by
    have := s5_mod5 hQ25
    have hmod5 : Q % 25 % 5 = Q % 5 := Nat.mod_mod_of_dvd Q (by decide)
    rwa [hmod5] at this
  let u := (Q + 1) / 6
  have hu : Q + 1 = 6 * u := by omega
  have hq1_add : q1 + 1 = (Q + 1) * (Q + 1) := by
    rw [hq1, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have hq1_36 : q1 + 1 = 36 * (u * u) := by
    rw [hq1_add, hu]
    calc
      6 * u * (6 * u) = 6 * (u * (6 * u)) := Nat.mul_assoc ..
      _ = 6 * (6 * (u * u)) := by rw [← Nat.mul_assoc u 6 u, Nat.mul_comm u 6, Nat.mul_assoc]
      _ = 36 * (u * u) := by rw [← Nat.mul_assoc]
  have hm2_eq : m2 = 18 * (u * u) := by rw [hm2, hq1_36]; omega
  have h2m2 : 2 * m2 = q1 + 1 := by omega
  have hm2_6 : m2 % 6 = 0 := by omega
  have hq2_add : q2 + 1 = m2 * (2 * m2 + 1) := by
    rw [hq2]; exact step_succ_id (a := 1) h2m2.symm
  let w := u * u * (2 * m2 + 1)
  have hq2_18 : q2 + 1 = 18 * w := by
    calc
      q2 + 1 = m2 * (2 * m2 + 1) := hq2_add
      _ = 18 * (u * u) * (2 * m2 + 1) := by rw [hm2_eq]
      _ = 18 * w := Nat.mul_assoc 18 (u * u) (2 * m2 + 1)
  have hm3_eq : m3 = 6 * w := by rw [hm3, hq2_18]; omega
  have h3m3 : 3 * m3 = q2 + 1 := by omega
  have hm3_6 : m3 % 6 = 0 := by omega
  have hq3_add : q3 + 1 = m3 * (3 * m3 + 2) := by
    rw [hq3]; exact step_succ_id (a := 2) h3m3.symm
  have hq3_12 : q3 + 1 = 12 * (w * (9 * w + 1)) := by
    have hfac : 3 * (6 * w) + 2 = 2 * (9 * w + 1) := by omega
    calc
      q3 + 1 = m3 * (3 * m3 + 2) := hq3_add
      _ = 6 * w * (3 * (6 * w) + 2) := by rw [hm3_eq]
      _ = 6 * w * (2 * (9 * w + 1)) := by rw [hfac]
      _ = 6 * (w * (2 * (9 * w + 1))) := Nat.mul_assoc ..
      _ = 6 * (2 * (w * (9 * w + 1))) := by
        rw [← Nat.mul_assoc w 2, Nat.mul_comm w 2, Nat.mul_assoc]
      _ = 12 * (w * (9 * w + 1)) := by rw [← Nat.mul_assoc]
  have hm4_eq : m4 = 3 * (w * (9 * w + 1)) := by rw [hm4, hq3_12]; omega
  have h4m4 : 4 * m4 = q3 + 1 := by omega
  have hw_even : (w * (9 * w + 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    have : w % 2 = 0 ∨ w % 2 = 1 := by omega
    rcases this with hw0 | hw1
    · simp [hw0]
    · have : (9 * w + 1) % 2 = 0 := by omega
      simp [hw1, this]
  have hm4_6 : m4 % 6 = 0 := by omega
  have hm4_5 : m4 % 5 = 0 := by
    have hu5 : u % 5 = (Q + 1) % 5 := by omega
    rcases hQ5 with h1 | h2 | h4
    · have hu2 : u % 5 = 2 := by omega
      have huu : (u * u) % 5 = 4 := by rw [Nat.mul_mod, hu2]
      have hm2_5 : m2 % 5 = 2 := by rw [hm2_eq, Nat.mul_mod, huu]
      have hfac : (2 * m2 + 1) % 5 = 0 := by omega
      have hw5 : w % 5 = 0 := by dsimp [w]; rw [Nat.mul_mod, hfac]; simp
      rw [hm4_eq, Nat.mul_mod, Nat.mul_mod w, hw5]; simp
    · have hu3 : u % 5 = 3 := by omega
      have huu : (u * u) % 5 = 4 := by rw [Nat.mul_mod, hu3]
      have hm2_5 : m2 % 5 = 2 := by rw [hm2_eq, Nat.mul_mod, huu]
      have hfac : (2 * m2 + 1) % 5 = 0 := by omega
      have hw5 : w % 5 = 0 := by dsimp [w]; rw [Nat.mul_mod, hfac]; simp
      rw [hm4_eq, Nat.mul_mod, Nat.mul_mod w, hw5]; simp
    · have hu0 : u % 5 = 0 := by omega
      have huu : (u * u) % 5 = 0 := by rw [Nat.mul_mod, hu0]
      have hw5 : w % 5 = 0 := by dsimp [w]; rw [Nat.mul_mod, huu]; simp
      rw [hm4_eq, Nat.mul_mod, Nat.mul_mod w, hw5]; simp
  have hq4_add : q4 + 1 = m4 * (4 * m4 + 3) := by
    rw [hq4]; exact step_succ_id (a := 3) h4m4.symm
  have hq4_5 : (q4 + 1) % 5 = 0 := by rw [hq4_add, Nat.mul_mod, hm4_5]; simp
  have h5m5 : 5 * m5 = q4 + 1 := by rw [hm5]; omega
  have hm5_18 : m5 % 18 = 0 := by
    let z := m4 / 6
    have hz : m4 = 6 * z := by omega
    have hfac : 4 * (6 * z) + 3 = 3 * (8 * z + 1) := by omega
    have h18 : 5 * m5 = 18 * (z * (8 * z + 1)) := by
      calc
        5 * m5 = q4 + 1 := h5m5
        _ = m4 * (4 * m4 + 3) := hq4_add
        _ = 6 * z * (4 * (6 * z) + 3) := by rw [hz]
        _ = 6 * z * (3 * (8 * z + 1)) := by rw [hfac]
        _ = 6 * (z * (3 * (8 * z + 1))) := Nat.mul_assoc ..
        _ = 6 * (3 * (z * (8 * z + 1))) := by
          rw [← Nat.mul_assoc z 3, Nat.mul_comm z 3, Nat.mul_assoc]
        _ = 18 * (z * (8 * z + 1)) := by rw [← Nat.mul_assoc]
    omega
  have hm5_6 : m5 % 6 = 0 := by omega
  have hq5_add : q5 + 1 = m5 * (5 * m5 + 4) := by
    rw [hq5]; exact step_succ_id (a := 4) h5m5.symm
  have hq5_36 : ∃ v : Nat, q5 + 1 = 36 * v := by
    let t := m5 / 18
    have ht : m5 = 18 * t := by omega
    have hfac : 5 * (18 * t) + 4 = 2 * (45 * t + 2) := by omega
    refine ⟨t * (45 * t + 2), ?_⟩
    calc
      q5 + 1 = m5 * (5 * m5 + 4) := hq5_add
      _ = 18 * t * (5 * (18 * t) + 4) := by rw [ht]
      _ = 18 * t * (2 * (45 * t + 2)) := by rw [hfac]
      _ = 18 * (t * (2 * (45 * t + 2))) := Nat.mul_assoc ..
      _ = 18 * (2 * (t * (45 * t + 2))) := by
        rw [← Nat.mul_assoc t 2, Nat.mul_comm t 2, Nat.mul_assoc]
      _ = 36 * (t * (45 * t + 2)) := by rw [← Nat.mul_assoc]
  have h6m6 : 6 * m6 = q5 + 1 := by rcases hq5_36 with ⟨v, hv⟩; rw [hm6, hv]; omega
  have hm6_6 : m6 % 6 = 0 := by rcases hq5_36 with ⟨v, hv⟩; rw [hm6, hv]; omega
  -- Mod 7 chain
  have hq1_7 : q1 % 7 = 0 := by
    rw [hq1, Nat.mul_mod]
    rcases hQ7 with h0 | h5
    · simp [h0]
    · have : (Q + 2) % 7 = 0 := by omega
      simp [this]
  have hq2_7 : q2 % 7 = 0 := by rw [hq2, Nat.mul_mod, hq1_7]; simp
  have hq3_7 : q3 % 7 = 0 := by rw [hq3, Nat.mul_mod, hq2_7]; simp
  have hq4_7 : q4 % 7 = 0 := by rw [hq4, Nat.mul_mod, hq3_7]; simp
  have hq5_7 : q5 % 7 = 0 := by rw [hq5, Nat.mul_mod, hq4_7]; simp
  have hd6_7 : (m6 + 1) % 7 = 0 := by omega
  have hq6_49 : q6 % 49 = 0 := by
    have h1 : q5 = 7 * (q5 / 7) := by omega
    have h2 : m6 + 1 = 7 * ((m6 + 1) / 7) := by omega
    have h49 : q6 = 49 * ((q5 / 7) * ((m6 + 1) / 7)) := by
      calc
        q6 = q5 * (m6 + 1) := hq6
        _ = 7 * (q5 / 7) * (7 * ((m6 + 1) / 7)) := by rw [← h1, ← h2]
        _ = 7 * ((q5 / 7) * (7 * ((m6 + 1) / 7))) := Nat.mul_assoc ..
        _ = 7 * (7 * ((q5 / 7) * ((m6 + 1) / 7))) := by
          rw [← Nat.mul_assoc (q5 / 7) 7, Nat.mul_comm (q5 / 7) 7, Nat.mul_assoc]
        _ = 49 * ((q5 / 7) * ((m6 + 1) / 7)) := by rw [← Nat.mul_assoc]
    rw [h49]; omega
  have h7qn : 7 * qn = q6 := by rw [hqn]; omega
  have hqn2 : qn % 2 = 1 := by
    have hq5_2 : q5 % 2 = 1 := mod2_of_6m h6m6
    have hd6_2 : (m6 + 1) % 2 = 1 := by
      rw [Nat.add_mod]
      have : m6 % 2 = 0 := by
        have := Nat.mod_mod_of_dvd m6 (by decide : 2 ∣ 6)
        rw [hm6_6] at this; exact this.symm
      rw [this]
    have hq6_2 : q6 % 2 = 1 := by rw [hq6, Nat.mul_mod, hq5_2, hd6_2]
    exact mod2_of_mul7 (by rw [h7qn]; exact hq6_2)
  have hqn3 : qn % 3 = 2 := by
    have hq5_3 : q5 % 3 = 2 := mod3_of_6m h6m6
    have hd6_3 : (m6 + 1) % 3 = 1 := by
      rw [Nat.add_mod]
      have : m6 % 3 = 0 := by
        have := Nat.mod_mod_of_dvd m6 (by decide : 3 ∣ 6)
        rw [hm6_6] at this; exact this.symm
      rw [this]
    have hq6_3 : q6 % 3 = 2 := by rw [hq6, Nat.mul_mod, hq5_3, hd6_3]
    exact mod3_of_mul7 (by rw [h7qn]; exact hq6_3)
  have hqn7 : qn % 7 = 0 := mod7_of_mul7_mod49 (by rw [h7qn]; exact hq6_49)
  -- Mod 25 chain via single-step finite tables (depth 1, zero blowup)
  have hq1_m : q1 % 125 = n25_q1 (Q % 125) := by
    dsimp [n25_q1]; rw [hq1]; exact mul_add_mod' rfl rfl
  have hq1_in : q1 % 125 ∈ qs1Residues := by
    rw [hq1_m]
    have ⟨hsplit, hk⟩ := split_mod_125 Q
    rw [hsplit]
    exact n25_step1 ((Q % 125) / 25) hk (Q % 25) hQ25
  have hm2_m : m2 % 125 = ((q1 % 125 + 1) * 63) % 125 := by
    have hdiv := div_mod_by_inv (x := q1 + 1) (d := 2) (inv := 63) (M := 125)
      (by rw [← hm2]; exact h2m2) (by decide)
    rw [← hm2] at hdiv; rw [hdiv]; exact add_mul_mod' rfl
  have hq2_m : q2 % 125 = n25_q2 (q1 % 125) := by
    dsimp [n25_q2]; rw [hq2]; exact mul_add_mod' rfl hm2_m
  have hq2_in : q2 % 125 ∈ qs2Residues := by
    rw [hq2_m]; exact n25_step2 (q1 % 125) hq1_in
  have hm3_m : m3 % 125 = ((q2 % 125 + 1) * 42) % 125 := by
    have hdiv := div_mod_by_inv (x := q2 + 1) (d := 3) (inv := 42) (M := 125)
      (by rw [← hm3]; exact h3m3) (by decide)
    rw [← hm3] at hdiv; rw [hdiv]; exact add_mul_mod' rfl
  have hq3_m : q3 % 125 = n25_q3 (q2 % 125) := by
    dsimp [n25_q3]; rw [hq3]; exact mul_add_mod' rfl hm3_m
  have hq3_in : q3 % 125 ∈ qs2Residues := by
    rw [hq3_m]; exact n25_step3 (q2 % 125) hq2_in
  have hm4_m : m4 % 125 = ((q3 % 125 + 1) * 94) % 125 := by
    have hdiv := div_mod_by_inv (x := q3 + 1) (d := 4) (inv := 94) (M := 125)
      (by rw [← hm4]; exact h4m4) (by decide)
    rw [← hm4] at hdiv; rw [hdiv]; exact add_mul_mod' rfl
  have hq4_m : q4 % 125 = n25_q4 (q3 % 125) := by
    dsimp [n25_q4]; rw [hq4]; exact mul_add_mod' rfl hm4_m
  have hq4_in : q4 % 125 ∈ qs4Residues := by
    rw [hq4_m]; exact n25_step4 (q3 % 125) hq3_in
  have hm5_m : m5 % 25 = ((q4 % 125 + 1) % 125) / 5 := by
    have hadd : (q4 + 1) % 125 = (q4 % 125 + 1) % 125 := by
      rw [Nat.add_mod q4 1 125, Nat.add_mod (q4 % 125) 1 125, Nat.mod_mod]
    rw [← hadd, hm5]; exact div5_mod25 (q4 + 1)
  have hq5_m : q5 % 25 = n25_q5 (q4 % 125) := by
    have h4_25 : q4 % 125 % 25 = q4 % 25 := Nat.mod_mod_of_dvd q4 (by decide)
    have h5_25 : ((q4 % 125 + 1) % 125) / 5 % 25 = ((q4 % 125 + 1) % 125) / 5 := by
      rw [← hm5_m, Nat.mod_mod]
    dsimp [n25_q5]
    rw [hq5, Nat.mul_mod q4 (m5 + 1) 25, Nat.mul_mod (q4 % 125) (((q4 % 125 + 1) % 125) / 5 + 1) 25,
      h4_25, Nat.add_mod m5 1 25, Nat.add_mod (((q4 % 125 + 1) % 125) / 5) 1 25, hm5_m, h5_25]
  have hq5_in : q5 % 25 ∈ qs5Residues := by
    rw [hq5_m]; exact n25_step5 (q4 % 125) hq4_in
  have hm6_m : m6 % 25 = ((q5 % 25 + 1) * 21) % 25 := by
    have hdiv := div_mod_by_inv (x := q5 + 1) (d := 6) (inv := 21) (M := 25)
      (by rw [← hm6]; exact h6m6) (by decide)
    rw [← hm6] at hdiv; rw [hdiv]; exact add_mul_mod' rfl
  have hq6_m : q6 % 25 = n25_q6 (q5 % 25) := by
    dsimp [n25_q6]; rw [hq6]; exact mul_add_mod' rfl hm6_m
  have hq6_in : q6 % 25 ∈ qs6Residues := by
    rw [hq6_m]; exact n25_step6 (q5 % 25) hq5_in
  have hqn_m : qn % 25 = n25_qn (q6 % 25) := by
    have hdiv := div_mod_by_inv (x := q6) (d := 7) (inv := 18) (M := 25)
      (by rw [← hqn]; exact h7qn) (by decide)
    dsimp [n25_qn]; rwa [← hqn] at hdiv
  have hqn25 : qn % 25 ∈ s5Residues := by
    rw [hqn_m]; exact n25_step7 (q6 % 25) hq6_in
  exact ⟨⟨h2m2, hm2_6⟩, ⟨h3m3, hm3_6⟩, ⟨h4m4, hm4_6⟩, ⟨h5m5, hm5_6⟩, ⟨h6m6, hm6_6⟩,
    ⟨h7qn, hqn2, hqn3, hqn7, hqn25⟩⟩

private theorem greedyStep_stair {a q m q' : Nat} (ha : 1 ≤ a) (_ha6 : a ≤ 6)
    (hq : 0 < q) (hq' : 0 < q') (hm : a * m = q + 1) (hm6 : m % 6 = 0)
    (hq'eq : q' = q * (m + 1)) :
    GreedyStep 1 3 (a, q) (a + 1, q') ∧ GreedyStep 1 6 (a, q) (a + 1, q') := by
  have hmul : a * (m + 1) = a * m + a := Nat.mul_succ a m
  have hnum : a * (m + 1) = q + 1 * (a + 1) := by omega
  have hle : q ≤ a * (m + 1) := by omega
  have hlt3 : a * (m + 1) < q + a * 3 := by omega
  have hlt6 : a * (m + 1) < q + a * 6 := by omega
  have hd3 : IsGreedyDenom 1 3 a q (m + 1) :=
    isGreedyDenom_of_bounds hq (inProg_of_mod (by omega)) hle hlt3
  have hd6 : IsGreedyDenom 1 6 a q (m + 1) :=
    isGreedyDenom_of_bounds hq (inProg_of_mod (by omega)) hle hlt6
  have hden : q * (m + 1) = 1 * q' := by rw [hq'eq, Nat.one_mul]
  exact ⟨greedyStep_of_div (g := 1) hq hq' hd3 hnum hden,
    greedyStep_of_div (g := 1) hq hq' hd6 hnum hden⟩

private theorem pos_of_mul_eq {d x y : Nat} (hd : d * y = x) (hx : 0 < x) : 0 < y := by
  by_cases hy : y = 0
  · subst hy; simp at hd; omega
  · omega

private theorem greedyStep_step1 {Q q1 : Nat} (hQ : 0 < Q) (hq1 : 0 < q1)
    (hQ2 : Q % 2 = 1) (hQ3 : Q % 3 = 2) (hq1_eq : q1 = Q * (Q + 2)) :
    GreedyStep 1 3 (1, Q) (2, q1) ∧ GreedyStep 1 6 (1, Q) (2, q1) := by
  have hd1_3 : IsGreedyDenom 1 3 1 Q (Q + 2) :=
    isGreedyDenom_of_bounds hQ (inProg_of_mod (by omega)) (by omega) (by omega)
  have hd1_6 : IsGreedyDenom 1 6 1 Q (Q + 2) :=
    isGreedyDenom_of_bounds hQ (inProg_of_mod (by omega)) (by omega) (by omega)
  have hden : Q * (Q + 2) = 1 * q1 := by rw [hq1_eq, Nat.one_mul]
  exact ⟨greedyStep_of_div (g := 1) hQ hq1 hd1_3 (by omega) hden,
    greedyStep_of_div (g := 1) hQ hq1 hd1_6 (by omega) hden⟩

private theorem greedyStep_step6 {q5 m6 q6 qn : Nat} (hq5 : 0 < q5) (hqn : 0 < qn)
    (h6m6 : 6 * m6 = q5 + 1) (hm6_6 : m6 % 6 = 0) (hq6 : q6 = q5 * (m6 + 1))
    (h7qn : 7 * qn = q6) :
    GreedyStep 1 3 (6, q5) (1, qn) ∧ GreedyStep 1 6 (6, q5) (1, qn) := by
  have hmul : 6 * (m6 + 1) = 6 * m6 + 6 := Nat.mul_succ 6 m6
  have hd6_3 : IsGreedyDenom 1 3 6 q5 (m6 + 1) :=
    isGreedyDenom_of_bounds hq5 (inProg_of_mod (by omega)) (by omega) (by omega)
  have hd6_6 : IsGreedyDenom 1 6 6 q5 (m6 + 1) :=
    isGreedyDenom_of_bounds hq5 (inProg_of_mod (by omega)) (by omega) (by omega)
  have hden : q5 * (m6 + 1) = 7 * qn := by rw [← hq6, h7qn]
  exact ⟨greedyStep_of_div (g := 7) hq5 hqn hd6_3 (by omega) hden,
    greedyStep_of_div (g := 7) hq5 hqn hd6_6 (by omega) hden⟩

private theorem gcd_succ_self (k : Nat) : Nat.gcd (k + 1) k = 1 := by
  match k with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have h1 : (m + 2 + 1) % (m + 2) = 1 := by
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.gcd_one_left (m + 2)

private theorem gcd_of_mul_eq_succ {a m q : Nat} (h : a * m = q + 1) (ha : 1 < a) :
    Nat.gcd a q = 1 := by
  have hmod : q % a = a - 1 := by
    have : q + 1 = a * m := h.symm
    have hm : 0 < m := by
      by_cases h0 : m = 0
      · subst h0; simp at this
      · omega
    have hq : q = a * (m - 1) + (a - 1) := by
      have hmul : a * (m - 1) + a = a * m := by
        calc
          a * (m - 1) + a = a * (m - 1) + a * 1 := by rw [Nat.mul_one]
          _ = a * ((m - 1) + 1) := (Nat.mul_add a (m - 1) 1).symm
          _ = a * m := by rw [Nat.sub_add_cancel hm]
      omega
    rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.gcd_rec, hmod, Nat.gcd_comm]
  have ha_eq : a = (a - 1) + 1 := by omega
  rw [ha_eq]
  exact gcd_succ_self (a - 1)

/-- For every `Q` in `InTrap`, the orbit from `1/Q` executes 6 exact steps
valid simultaneously for `1 mod 3` and `1 mod 6` and reaches `1 / (nextTrapQ Q)`
with `InTrap (nextTrapQ Q)`. -/
theorem sixStep_of_inTrap {Q : Nat} (hQ : InTrap Q) : SixStepData Q := by
  have hge : 77 ≤ Q := inTrap_ge_77 hQ
  have ⟨hQ2, hQ3, hQ7, hQ25⟩ := (inTrap_iff_mods Q).1 hQ
  have halg := sixStep_alg (Q := Q) (q1 := step1Q Q) (m2 := step2M Q) (q2 := step2Q Q)
    (m3 := step3M Q) (q3 := step3Q Q) (m4 := step4M Q) (q4 := step4Q Q)
    (m5 := step5M Q) (q5 := step5Q Q) (m6 := step6M Q) (q6 := step6Q Q) (qn := nextTrapQ Q)
    hQ2 hQ3 hQ7 hQ25 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rcases halg with ⟨⟨h2m2, hm2_6⟩, ⟨h3m3, hm3_6⟩, ⟨h4m4, hm4_6⟩, ⟨h5m5, hm5_6⟩,
    ⟨h6m6, hm6_6⟩, ⟨h7qn, hqn2, hqn3, hqn7, hqn25⟩⟩
  have hq0_pos : 0 < Q := Nat.lt_of_lt_of_le (by decide) hge
  have hq1_pos : 0 < step1Q Q := Nat.mul_pos hq0_pos (Nat.add_pos_right Q (by decide))
  have hq2_pos : 0 < step2Q Q := Nat.mul_pos hq1_pos (Nat.succ_pos _)
  have hq3_pos : 0 < step3Q Q := Nat.mul_pos hq2_pos (Nat.succ_pos _)
  have hq4_pos : 0 < step4Q Q := Nat.mul_pos hq3_pos (Nat.succ_pos _)
  have hq5_pos : 0 < step5Q Q := Nat.mul_pos hq4_pos (Nat.succ_pos _)
  have hq6_raw_pos : 0 < step6Q Q := Nat.mul_pos hq5_pos (Nat.succ_pos _)
  have hq6_pos : 0 < nextTrapQ Q := pos_of_mul_eq h7qn hq6_raw_pos
  have hs1 := greedyStep_step1 hq0_pos hq1_pos hQ2 hQ3 rfl
  have hs2 := greedyStep_stair (a := 2) (q := step1Q Q) (m := step2M Q) (q' := step2Q Q)
    (by decide) (by decide) hq1_pos hq2_pos h2m2 hm2_6 rfl
  have hs3 := greedyStep_stair (a := 3) (q := step2Q Q) (m := step3M Q) (q' := step3Q Q)
    (by decide) (by decide) hq2_pos hq3_pos h3m3 hm3_6 rfl
  have hs4 := greedyStep_stair (a := 4) (q := step3Q Q) (m := step4M Q) (q' := step4Q Q)
    (by decide) (by decide) hq3_pos hq4_pos h4m4 hm4_6 rfl
  have hs5 := greedyStep_stair (a := 5) (q := step4Q Q) (m := step5M Q) (q' := step5Q Q)
    (by decide) (by decide) hq4_pos hq5_pos h5m5 hm5_6 rfl
  have hs6 := greedyStep_step6 hq5_pos hq6_pos h6m6 hm6_6 rfl h7qn
  have hnext_trap : InTrap (nextTrapQ Q) :=
    (inTrap_iff_mods _).2 ⟨hqn2, hqn3, Or.inl hqn7, hqn25⟩
  have hlt0 : IsLowestTerms (1, Q) 1 Q := ⟨hq0_pos, hq0_pos, rfl, Nat.gcd_one_left Q⟩
  have hlt1 : IsLowestTerms (2, step1Q Q) 2 (step1Q Q) :=
    ⟨hq1_pos, hq1_pos, rfl, gcd_of_mul_eq_succ h2m2 (by decide)⟩
  have hlt2 : IsLowestTerms (3, step2Q Q) 3 (step2Q Q) :=
    ⟨hq2_pos, hq2_pos, rfl, gcd_of_mul_eq_succ h3m3 (by decide)⟩
  have hlt3 : IsLowestTerms (4, step3Q Q) 4 (step3Q Q) :=
    ⟨hq3_pos, hq3_pos, rfl, gcd_of_mul_eq_succ h4m4 (by decide)⟩
  have hlt4 : IsLowestTerms (5, step4Q Q) 5 (step4Q Q) :=
    ⟨hq4_pos, hq4_pos, rfl, gcd_of_mul_eq_succ h5m5 (by decide)⟩
  have hlt5 : IsLowestTerms (6, step5Q Q) 6 (step5Q Q) :=
    ⟨hq5_pos, hq5_pos, rfl, gcd_of_mul_eq_succ h6m6 (by decide)⟩
  exact
    { hq0_pos := hq0_pos, hq1_pos := hq1_pos, hq2_pos := hq2_pos, hq3_pos := hq3_pos
      hq4_pos := hq4_pos, hq5_pos := hq5_pos, hq6_pos := hq6_pos
      s1_3 := hs1.1, s2_3 := hs2.1, s3_3 := hs3.1, s4_3 := hs4.1, s5_3 := hs5.1, s6_3 := hs6.1
      s1_6 := hs1.2, s2_6 := hs2.2, s3_6 := hs3.2, s4_6 := hs4.2, s5_6 := hs5.2, s6_6 := hs6.2
      lt0 := hlt0, lt1 := hlt1, lt2 := hlt2, lt3 := hlt3, lt4 := hlt4, lt5 := hlt5
      next_trap := hnext_trap }

/-- Block `b` starting denominator obtained by iterating `nextTrapQ` `b` times. -/
def trapBlockQ (Q : Nat) : Nat → Nat
  | 0 => Q
  | b + 1 => nextTrapQ (trapBlockQ Q b)

/-- Infinite staircase orbit starting from `(1, Q)`. -/
def trapOrbit (Q : Nat) (n : Nat) : Nat × Nat :=
  let b := n / 6
  let q := trapBlockQ Q b
  match n % 6 with
  | 0 => (1, q)
  | 1 => (2, step1Q q)
  | 2 => (3, step2Q q)
  | 3 => (4, step3Q q)
  | 4 => (5, step4Q q)
  | _ => (6, step5Q q)

theorem trapBlockQ_inTrap {Q : Nat} (hQ : InTrap Q) (b : Nat) :
    InTrap (trapBlockQ Q b) := by
  induction b with
  | zero => exact hQ
  | succ b ih => exact (sixStep_of_inTrap ih).next_trap

theorem trapOrbit_step_3 {Q : Nat} (hQ : InTrap Q) (n : Nat) :
    GreedyStep 1 3 (trapOrbit Q n) (trapOrbit Q (n + 1)) := by
  have hd := sixStep_of_inTrap (trapBlockQ_inTrap hQ (n / 6))
  have hrem : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hrem with h0 | h1 | h2 | h3 | h4 | h5
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 1 := by omega
    simpa [trapOrbit, h0, hdiv, hmod] using hd.s1_3
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 2 := by omega
    simpa [trapOrbit, h1, hdiv, hmod] using hd.s2_3
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 3 := by omega
    simpa [trapOrbit, h2, hdiv, hmod] using hd.s3_3
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 4 := by omega
    simpa [trapOrbit, h3, hdiv, hmod] using hd.s4_3
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 5 := by omega
    simpa [trapOrbit, h4, hdiv, hmod] using hd.s5_3
  · have hdiv : (n + 1) / 6 = n / 6 + 1 := by omega
    have hmod : (n + 1) % 6 = 0 := by omega
    simpa [trapOrbit, trapBlockQ, h5, hdiv, hmod] using hd.s6_3

theorem trapOrbit_step_6 {Q : Nat} (hQ : InTrap Q) (n : Nat) :
    GreedyStep 1 6 (trapOrbit Q n) (trapOrbit Q (n + 1)) := by
  have hd := sixStep_of_inTrap (trapBlockQ_inTrap hQ (n / 6))
  have hrem : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hrem with h0 | h1 | h2 | h3 | h4 | h5
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 1 := by omega
    simpa [trapOrbit, h0, hdiv, hmod] using hd.s1_6
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 2 := by omega
    simpa [trapOrbit, h1, hdiv, hmod] using hd.s2_6
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 3 := by omega
    simpa [trapOrbit, h2, hdiv, hmod] using hd.s3_6
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 4 := by omega
    simpa [trapOrbit, h3, hdiv, hmod] using hd.s4_6
  · have hdiv : (n + 1) / 6 = n / 6 := by omega
    have hmod : (n + 1) % 6 = 5 := by omega
    simpa [trapOrbit, h4, hdiv, hmod] using hd.s5_6
  · have hdiv : (n + 1) / 6 = n / 6 + 1 := by omega
    have hmod : (n + 1) % 6 = 0 := by omega
    simpa [trapOrbit, trapBlockQ, h5, hdiv, hmod] using hd.s6_6

/-- **Six-step staircase (`1, 2, 3, 4, 5, 6`) and closure on all 22 classes modulo `1050`.** -/
theorem trap_six_step_staircase (Q : Nat) (hQ : InTrap Q) :
    ∃ s : Nat → Nat × Nat, s 0 = (1, Q) ∧ (∀ n : Nat, GreedyStep 1 3 (s n) (s (n + 1))) ∧
      ∀ b : Nat, ∃ q0 q1 q2 q3 q4 q5 : Nat, InTrap q0 ∧
        IsLowestTerms (s (6 * b)) 1 q0 ∧ IsLowestTerms (s (6 * b + 1)) 2 q1 ∧
        IsLowestTerms (s (6 * b + 2)) 3 q2 ∧ IsLowestTerms (s (6 * b + 3)) 4 q3 ∧
        IsLowestTerms (s (6 * b + 4)) 5 q4 ∧ IsLowestTerms (s (6 * b + 5)) 6 q5 := by
  refine ⟨trapOrbit Q, by simp [trapOrbit, trapBlockQ], trapOrbit_step_3 hQ, fun b => ?_⟩
  let q := trapBlockQ Q b
  have hqb : InTrap q := trapBlockQ_inTrap hQ b
  have hd := sixStep_of_inTrap hqb
  refine ⟨q, step1Q q, step2Q q, step3Q q, step4Q q, step5Q q, hqb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdiv : (6 * b) / 6 = b := by omega
    have hmod : (6 * b) % 6 = 0 := by omega
    simpa [trapOrbit, hdiv, hmod] using hd.lt0
  · have hdiv : (6 * b + 1) / 6 = b := by omega
    have hmod : (6 * b + 1) % 6 = 1 := by omega
    simpa [trapOrbit, hdiv, hmod] using hd.lt1
  · have hdiv : (6 * b + 2) / 6 = b := by omega
    have hmod : (6 * b + 2) % 6 = 2 := by omega
    simpa [trapOrbit, hdiv, hmod] using hd.lt2
  · have hdiv : (6 * b + 3) / 6 = b := by omega
    have hmod : (6 * b + 3) % 6 = 3 := by omega
    simpa [trapOrbit, hdiv, hmod] using hd.lt3
  · have hdiv : (6 * b + 4) / 6 = b := by omega
    have hmod : (6 * b + 4) % 6 = 4 := by omega
    simpa [trapOrbit, hdiv, hmod] using hd.lt4
  · have hdiv : (6 * b + 5) / 6 = b := by omega
    have hmod : (6 * b + 5) % 6 = 5 := by omega
    simpa [trapOrbit, hdiv, hmod] using hd.lt5

/-- **Non-termination on the full 22-class `1 mod 3` trap (distinct and memoryless forms).** -/
theorem inTrap_never_stops (Q : Nat) (hQ : InTrap Q) :
    DistinctGreedyNeverStops 1 3 1 Q ∧ GreedyNeverStops 1 3 1 Q := by
  have hge := inTrap_ge_77 hQ
  have hmem : GreedyNeverStops 1 3 1 Q :=
    ⟨trapOrbit Q, by simp [trapOrbit, trapBlockQ], trapOrbit_step_3 hQ⟩
  exact ⟨(greedy_never_stops_implies_distinct 1 3 1 Q (by decide) (by decide) (by omega)
    (by omega) (by omega)).2 hmem, hmem⟩

private theorem inTrap_never_stops_6 (Q : Nat) (hQ : InTrap Q) :
    DistinctGreedyNeverStops 1 6 1 Q ∧ GreedyNeverStops 1 6 1 Q := by
  have hge := inTrap_ge_77 hQ
  have hmem : GreedyNeverStops 1 6 1 Q :=
    ⟨trapOrbit Q, by simp [trapOrbit, trapBlockQ], trapOrbit_step_6 hQ⟩
  exact ⟨(greedy_never_stops_implies_distinct 1 6 1 Q (by decide) (by decide) (by omega)
    (by omega) (by omega)).2 hmem, hmem⟩

private theorem step_3_17_to_4_119_3 : GreedyStep 1 3 (3, 17) (4, 119) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨2, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_4_119_to_5_3689_3 : GreedyStep 1 3 (4, 119) (5, 3689) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨10, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_5_3689_to_6_2726171_3 : GreedyStep 1 3 (5, 3689) (6, 2726171) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨246, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_6_2726171_to_trap_3 : GreedyStep 1 3 (6, 2726171) (1, 176953033439) :=
  greedyStep_of_div (g := 7) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨151454, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem inTrap_176953033439 : InTrap 176953033439 :=
  (inTrap_iff_mod _).2 (by decide)

/-- **Witness `3/17` for `1 mod 3`: finite distinct sum `[7, 34, 238]`, yet greedy never terminates.** -/
theorem three_seventeenths_counterexample :
    DistinctGreedyNeverStops 1 3 3 17 ∧ GreedyNeverStops 1 3 3 17 ∧
      IsDistinctUnitFractionSum 1 3 3 17 [7, 34, 238] := by
  have hmem : GreedyNeverStops 1 3 3 17 :=
    greedy_never_stops_cons step_3_17_to_4_119_3
      (greedy_never_stops_cons step_4_119_to_5_3689_3
        (greedy_never_stops_cons step_5_3689_to_6_2726171_3
          (greedy_never_stops_cons step_6_2726171_to_trap_3
            (inTrap_never_stops _ inTrap_176953033439).2)))
  have hdist : DistinctGreedyNeverStops 1 3 3 17 :=
    (greedy_never_stops_implies_distinct 1 3 3 17 (by decide) (by decide) (by decide)
      (by decide) (by decide)).2 hmem
  have hsum : IsDistinctUnitFractionSum 1 3 3 17 [7, 34, 238] := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨⟨2, rfl⟩, by decide⟩
    · exact ⟨⟨11, rfl⟩, by decide⟩
    · exact ⟨⟨79, rfl⟩, by decide⟩
  exact ⟨hdist, hmem, hsum⟩

/-- **Witness `1/77` for `1 mod 3`: smallest denominator `77` (largest unit fraction) in the 22-class trap.** -/
theorem one_seventy_seventh_counterexample :
    DistinctGreedyNeverStops 1 3 1 77 ∧ GreedyNeverStops 1 3 1 77 ∧
      IsDistinctUnitFractionSum 1 3 1 77 [88, 616] := by
  have h77 : InTrap 77 := ⟨0, 77, rfl, by decide⟩
  have hns := inTrap_never_stops 77 h77
  have hsum : IsDistinctUnitFractionSum 1 3 1 77 [88, 616] := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨⟨29, rfl⟩, by decide⟩
    · exact ⟨⟨205, rfl⟩, by decide⟩
  exact ⟨hns.1, hns.2, hsum⟩

/-- **Witness `1/119` for `1 mod 3`: PR #7716 witness inside the 22-class trap.** -/
theorem one_one_hundred_nineteenth_counterexample :
    DistinctGreedyNeverStops 1 3 1 119 ∧ GreedyNeverStops 1 3 1 119 ∧
      IsDistinctUnitFractionSum 1 3 1 119 [136, 952] := by
  have h119 : InTrap 119 := ⟨0, 119, rfl, by decide⟩
  have hns := inTrap_never_stops 119 h119
  have hsum : IsDistinctUnitFractionSum 1 3 1 119 [136, 952] := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨⟨45, rfl⟩, by decide⟩
    · exact ⟨⟨317, rfl⟩, by decide⟩
  exact ⟨hns.1, hns.2, hsum⟩

private theorem step_3_17_to_4_119_6 : GreedyStep 1 6 (3, 17) (4, 119) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨1, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_4_119_to_5_3689_6 : GreedyStep 1 6 (4, 119) (5, 3689) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨5, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_5_3689_to_6_2726171_6 : GreedyStep 1 6 (5, 3689) (6, 2726171) :=
  greedyStep_of_div (g := 1) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨123, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

private theorem step_6_2726171_to_trap_6 : GreedyStep 1 6 (6, 2726171) (1, 176953033439) :=
  greedyStep_of_div (g := 7) (by decide) (by decide)
    (isGreedyDenom_of_bounds (by decide) ⟨75727, rfl⟩ (by decide) (by decide))
    (by decide) (by decide)

/-- **Progression `1 mod 6`: non-termination on all `InTrap` starts and `3/17`, plus `1/77` sum.** -/
theorem one_mod_six_never_stops :
    (∀ Q : Nat, InTrap Q → DistinctGreedyNeverStops 1 6 1 Q ∧ GreedyNeverStops 1 6 1 Q) ∧
      DistinctGreedyNeverStops 1 6 3 17 ∧ GreedyNeverStops 1 6 3 17 ∧
      IsDistinctUnitFractionSum 1 6 1 77 [85, 1285, 4369, 4675, 764575] := by
  have h4_119_mem : GreedyNeverStops 1 6 4 119 :=
    greedy_never_stops_cons step_4_119_to_5_3689_6
      (greedy_never_stops_cons step_5_3689_to_6_2726171_6
        (greedy_never_stops_cons step_6_2726171_to_trap_6
          (inTrap_never_stops_6 _ inTrap_176953033439).2))
  have h3_17_mem : GreedyNeverStops 1 6 3 17 :=
    greedy_never_stops_cons step_3_17_to_4_119_6 h4_119_mem
  have h3_17_dist : DistinctGreedyNeverStops 1 6 3 17 := by
    rcases h4_119_mem with ⟨s, hs0, hsteps⟩
    let D' : Nat → Nat := fun n => Classical.choose (hsteps n).2.2
    have hD' : ∀ n, IsGreedyDenom 1 6 (s n).1 (s n).2 (D' n) ∧
        (s (n + 1)).1 * ((s n).2 * D' n) + (s n).2 * (s (n + 1)).2 =
          (s n).1 * D' n * (s (n + 1)).2 :=
      fun n => Classical.choose_spec (hsteps n).2.2
    have hinv : ∀ n, 0 < (s n).2 ∧ 1 * (s n).1 < (s n).2 ∧ 6 * (s n).1 ≤ (s n).2 := by
      intro n
      induction n with
      | zero => rw [hs0]; decide
      | succ n ih =>
        have hsn1 := (hsteps n).2.1
        have hsh := greedy_step_shrink (by decide) ih.1 hsn1 ih.2.1 ih.2.2
          (hD' n).1 (hD' n).2
        exact ⟨hsn1, hsh.2.2.1, hsh.2.2.2⟩
    have hmono' : ∀ n, D' n < D' (n + 1) := by
      intro n
      have hsh := greedy_step_shrink (by decide) (hinv n).1 (hsteps n).2.1
        (hinv n).2.1 (hinv n).2.2 (hD' n).1 (hD' n).2
      have hnext_le := (hD' (n + 1)).1.2.2.1
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hsh.2.1 hnext_le)
    have hD0_gt7 : 7 < D' 0 := by
      have hle := (hD' 0).1.2.2.1
      rw [hs0] at hle
      omega
    let S : Nat → Nat × Nat := fun n => match n with | 0 => (3, 17) | n + 1 => s n
    let D : Nat → Nat := fun n => match n with | 0 => 7 | n + 1 => D' n
    have hmono : ∀ n, D n < D (n + 1) := by
      intro n
      cases n with
      | zero => exact hD0_gt7
      | succ n => exact hmono' n
    have hnotmem := not_mem_range_map_of_strict_mono hmono
    refine ⟨S, D, rfl, by decide, fun n => ?_⟩
    cases n with
    | zero =>
      have hd7 : IsGreedyDenom 1 6 3 17 7 :=
        isGreedyDenom_of_bounds (by decide) ⟨1, rfl⟩ (by decide) (by decide)
      refine ⟨by dsimp [S]; rw [hs0]; decide, ?_, ?_⟩
      · refine ⟨hd7.1, hd7.2.1, hnotmem 0, hd7.2.2.1, fun e he _ hqe => hd7.2.2.2 e he hqe⟩
      · dsimp [S, D]; rw [hs0]; decide
    | succ n =>
      refine ⟨(hsteps n).2.1, ?_, (hD' n).2⟩
      exact ⟨(hD' n).1.1, (hD' n).1.2.1, hnotmem (n + 1), (hD' n).1.2.2.1,
        fun e he _ hqe => (hD' n).1.2.2.2 e he hqe⟩
  have hsum77 : IsDistinctUnitFractionSum 1 6 1 77 [85, 1285, 4369, 4675, 764575] := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨14, rfl⟩, by decide⟩
    · exact ⟨⟨214, rfl⟩, by decide⟩
    · exact ⟨⟨728, rfl⟩, by decide⟩
    · exact ⟨⟨779, rfl⟩, by decide⟩
    · exact ⟨⟨127429, rfl⟩, by decide⟩
  exact ⟨inTrap_never_stops_6, h3_17_dist, h3_17_mem, hsum77⟩

private theorem shared_denom_of_greedySteps {c1 k1 c2 k2 : Nat} {x y : Nat × Nat}
    (h1 : GreedyStep c1 k1 x y) (h2 : GreedyStep c2 k2 x y) :
    ∃ d : Nat, IsGreedyDenom c1 k1 x.1 x.2 d ∧ IsGreedyDenom c2 k2 x.1 x.2 d := by
  rcases h1 with ⟨hx, hy, d1, hd1, heq1⟩
  rcases h2 with ⟨_, _, d2, hd2, heq2⟩
  have hm1 : (y.1 * (x.2 * d1) + x.2 * y.2) * d2 = (x.1 * d1 * y.2) * d2 :=
    congrArg (· * d2) heq1
  have hm2 : (y.1 * (x.2 * d2) + x.2 * y.2) * d1 = (x.1 * d2 * y.2) * d1 :=
    congrArg (· * d1) heq2
  rw [Nat.add_mul] at hm1 hm2
  have hlhs : y.1 * (x.2 * d1) * d2 = y.1 * (x.2 * d2) * d1 := by
    calc
      y.1 * (x.2 * d1) * d2 = y.1 * x.2 * (d1 * d2) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      _ = y.1 * x.2 * (d2 * d1) := by rw [Nat.mul_comm d1 d2]
      _ = y.1 * (x.2 * d2) * d1 := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  have hrhs : x.1 * d1 * y.2 * d2 = x.1 * d2 * y.2 * d1 := by
    calc
      x.1 * d1 * y.2 * d2 = x.1 * (d1 * (y.2 * d2)) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
      _ = x.1 * (y.2 * (d1 * d2)) := by
        rw [← Nat.mul_assoc d1 y.2 d2, Nat.mul_comm d1 y.2, Nat.mul_assoc]
      _ = x.1 * (y.2 * (d2 * d1)) := by rw [Nat.mul_comm d1 d2]
      _ = x.1 * (d2 * (y.2 * d1)) := by
        rw [← Nat.mul_assoc y.2 d2 d1, Nat.mul_comm y.2 d2, Nat.mul_assoc]
      _ = x.1 * d2 * y.2 * d1 := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
  have hmul : (x.2 * y.2) * d2 = (x.2 * y.2) * d1 := by omega
  have hdeq : d2 = d1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hx hy) hmul
  subst hdeq
  exact ⟨d2, hd1, hd2⟩

private def orbit317 : Nat → Nat × Nat
  | 0 => (3, 17)
  | 1 => (4, 119)
  | 2 => (5, 3689)
  | 3 => (6, 2726171)
  | n + 4 => trapOrbit 176953033439 n

private theorem orbit317_steps (n : Nat) :
    GreedyStep 1 3 (orbit317 n) (orbit317 (n + 1)) ∧
      GreedyStep 1 6 (orbit317 n) (orbit317 (n + 1)) := by
  match n with
  | 0 => exact ⟨step_3_17_to_4_119_3, step_3_17_to_4_119_6⟩
  | 1 => exact ⟨step_4_119_to_5_3689_3, step_4_119_to_5_3689_6⟩
  | 2 => exact ⟨step_5_3689_to_6_2726171_3, step_5_3689_to_6_2726171_6⟩
  | 3 =>
    simpa [orbit317, trapOrbit, trapBlockQ] using
      And.intro step_6_2726171_to_trap_3 step_6_2726171_to_trap_6
  | n + 4 =>
    exact ⟨trapOrbit_step_3 inTrap_176953033439 n, trapOrbit_step_6 inTrap_176953033439 n⟩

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
  constructor
  · intro Q hQ
    let D : Nat → Nat := fun n =>
      Classical.choose (shared_denom_of_greedySteps (trapOrbit_step_3 hQ n) (trapOrbit_step_6 hQ n))
    refine ⟨trapOrbit Q, D, by simp [trapOrbit, trapBlockQ], fun n => ?_⟩
    have hD := Classical.choose_spec
      (shared_denom_of_greedySteps (trapOrbit_step_3 hQ n) (trapOrbit_step_6 hQ n))
    exact ⟨hD.1, hD.2, trapOrbit_step_3 hQ n, trapOrbit_step_6 hQ n⟩
  · let D : Nat → Nat := fun n =>
      Classical.choose (shared_denom_of_greedySteps (orbit317_steps n).1 (orbit317_steps n).2)
    refine ⟨orbit317, D, rfl, fun n => ?_⟩
    have hD := Classical.choose_spec
      (shared_denom_of_greedySteps (orbit317_steps n).1 (orbit317_steps n).2)
    exact ⟨hD.1, hD.2, (orbit317_steps n).1, (orbit317_steps n).2⟩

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
  constructor
  · intro q hq hq3
    have hqmod : q % 3 = 2 := congrMod_iff_mod_eq.1 hq3
    have hd : IsGreedyDenom 1 3 1 q (q + 2) :=
      isGreedyDenom_of_bounds hq (inProg_of_mod (by omega)) (by omega) (by omega)
    have hstep : GreedyStep 1 3 (1, q) (2, q * (q + 2)) :=
      greedyStep_of_div (g := 1) hq (Nat.mul_pos hq (Nat.add_pos_right q (by decide))) hd
        (by omega) (by simp)
    have hsq : q * (q + 2) + 1 = (q + 1) * (q + 1) := by
      calc
        q * (q + 2) + 1 = q * q + q * 2 + 1 := by rw [Nat.mul_add]
        _ = (q * q + q) + (q + 1) := by omega
        _ = q * (q + 1) + 1 * (q + 1) := by rw [Nat.mul_succ, Nat.one_mul]
        _ = (q + 1) * (q + 1) := (Nat.add_mul q 1 (q + 1)).symm
    exact ⟨hd, hstep, hsq⟩
  · intro a q m ha hq hqam hm3
    have hmmod : m % 3 = 0 := congrMod_iff_mod_eq.1 hm3
    have hmul : a * (m + 1) = q + (a + 1) := by
      rw [Nat.mul_succ, ← hqam]; omega
    have hd : IsGreedyDenom 1 3 a q (m + 1) :=
      isGreedyDenom_of_bounds hq (inProg_of_mod (by omega)) (by omega) (by omega)
    have hstep : GreedyStep 1 3 (a, q) (a + 1, q * (m + 1)) :=
      greedyStep_of_div (g := 1) hq (Nat.mul_pos hq (Nat.succ_pos m)) hd
        (by rw [Nat.one_mul]; exact hmul) (by simp)
    have hid : q * (m + 1) + 1 = m * (q + a) := by
      have h1 : (q + 1) * (m + 1) = q * (m + 1) + m + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (q + 1) * (m + 1) = a * m * (m + 1) := by rw [hqam]
      have h3 : a * m * (m + 1) = m * (q + a) + m := by
        calc
          a * m * (m + 1) = a * m * m + a * m := Nat.mul_succ (a * m) m
          _ = m * (a * m) + m * a := by rw [Nat.mul_comm (a * m) m, Nat.mul_comm a m]
          _ = m * (q + 1) + m * a := by rw [← hqam]
          _ = m * q + m + m * a := by rw [Nat.mul_succ]
          _ = (m * q + m * a) + m := by omega
          _ = m * (q + a) + m := by rw [← Nat.mul_add]
      omega
    exact ⟨hd, hmul, hstep, hid⟩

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
  intro s d1 q1 d2 q2 m3 d3 q3 m4 d4
  have hQ_pos : 0 < Q := by omega
  have hQ2 : Q + 2 = d1 := by dsimp [d1]; omega
  have hQ3 : CongrMod 3 Q 2 := congrMod_iff_mod_eq.2 (by omega)
  have h1 := greedy_one_mod_three_single_step.1 Q hQ_pos hQ3
  have hd1 : IsGreedyDenom 1 3 1 Q d1 := by simpa [hQ2] using h1.1
  have hs1 : GreedyStep 1 3 (1, Q) (2, q1) := by simpa [q1, hQ2] using h1.2.1
  have hq1_sq : q1 + 1 = (Q + 1) * (Q + 1) := by simpa [q1, hQ2] using h1.2.2
  have hq1_id : q1 + 1 = 36 * s := by
    rw [hq1_sq, hQ]
    calc
      6 * c * (6 * c) = 6 * (c * (6 * c)) := Nat.mul_assoc 6 c (6 * c)
      _ = 6 * (6 * (c * c)) := by
        rw [← Nat.mul_assoc c 6 c, Nat.mul_comm c 6, Nat.mul_assoc]
      _ = 6 * 6 * (c * c) := (Nat.mul_assoc 6 6 (c * c)).symm
      _ = 36 * s := rfl
  have hq1_pos : 0 < q1 := Nat.mul_pos hQ_pos (by dsimp [d1]; omega)
  have h2m2 : q1 + 1 = 2 * (18 * s) := by omega
  have hm2_3 : CongrMod 3 (18 * s) 0 := congrMod_iff_mod_eq.2 (by omega)
  have h2 := greedy_one_mod_three_single_step.2 2 q1 (18 * s) (by decide) hq1_pos h2m2 hm2_3
  have hd2 : IsGreedyDenom 1 3 2 q1 d2 := h2.1
  have hs2 : GreedyStep 1 3 (2, q1) (3, q2) := h2.2.2.1
  have h3m3 : q2 + 1 = 3 * m3 := by
    have h2id : q2 + 1 = 18 * s * (q1 + 2) := h2.2.2.2
    have hq1p2 : q1 + 2 = 36 * s + 1 := by omega
    rw [h2id, hq1p2]
    dsimp [m3]
    have h18 : 18 * s = 3 * (6 * s) := by omega
    rw [h18, Nat.mul_assoc]
  have hq2_pos : 0 < q2 := Nat.mul_pos hq1_pos (Nat.succ_pos _)
  have hm3_3 : CongrMod 3 m3 0 := by
    apply congrMod_iff_mod_eq.2
    dsimp [m3]
    have h6 : 6 * s = 3 * (2 * s) := by omega
    rw [h6, Nat.mul_assoc]
    omega
  have h3 := greedy_one_mod_three_single_step.2 3 q2 m3 (by decide) hq2_pos h3m3 hm3_3
  have hd3 : IsGreedyDenom 1 3 3 q2 d3 := h3.1
  have hs3 : GreedyStep 1 3 (3, q2) (4, q3) := h3.2.2.1
  have hq2p3 : q2 + 3 = 2 * (324 * s * s + 9 * s + 1) := by
    have hq2_expand : q2 + 1 = 648 * s * s + 18 * s := by
      rw [h3m3]
      dsimp [m3]
      calc
        3 * (6 * s * (36 * s + 1)) = 18 * s * (36 * s + 1) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        _ = 18 * s * (36 * s) + 18 * s := Nat.mul_succ (18 * s) (36 * s)
        _ = 648 * s * s + 18 * s := by
          have : 18 * s * (36 * s) = 648 * s * s := by
            calc
              18 * s * (36 * s) = 18 * (s * (36 * s)) := Nat.mul_assoc ..
              _ = 18 * (36 * (s * s)) := by
                rw [← Nat.mul_assoc s 36 s, Nat.mul_comm s 36, Nat.mul_assoc]
              _ = (18 * 36) * (s * s) := (Nat.mul_assoc 18 36 (s * s)).symm
              _ = 648 * s * s := (Nat.mul_assoc 648 s s).symm
          rw [this]
    have h2s : 2 * (324 * s * s) = 648 * s * s := by
      rw [← Nat.mul_assoc 2 (324 * s) s, ← Nat.mul_assoc 2 324 s]
    rw [Nat.mul_add, Nat.mul_add, h2s]
    omega
  have h4m4 : q3 + 1 = 4 * m4 := by
    have h3id : q3 + 1 = m3 * (q2 + 3) := h3.2.2.2
    rw [h3id, hq2p3]
    dsimp [m3, m4]
    have h6 : 6 * s = 2 * (3 * s) := by omega
    rw [h6, Nat.mul_assoc 2 (3 * s) (36 * s + 1)]
    let A := 3 * s * (36 * s + 1)
    let B := 324 * s * s + 9 * s + 1
    change 2 * A * (2 * B) = 4 * (A * B)
    calc
      2 * A * (2 * B) = 2 * (A * (2 * B)) := Nat.mul_assoc ..
      _ = 2 * (2 * (A * B)) := by rw [← Nat.mul_assoc A 2 B, Nat.mul_comm A 2, Nat.mul_assoc]
      _ = (2 * 2) * (A * B) := (Nat.mul_assoc 2 2 (A * B)).symm
      _ = 4 * (A * B) := rfl
  have hq3_pos : 0 < q3 := Nat.mul_pos hq2_pos (Nat.succ_pos _)
  have hm4_3 : CongrMod 3 m4 0 := by
    apply congrMod_iff_mod_eq.2
    dsimp [m4]
    have h3f : 3 * s * (36 * s + 1) * (324 * s * s + 9 * s + 1) =
        3 * (s * (36 * s + 1) * (324 * s * s + 9 * s + 1)) := by
      rw [Nat.mul_assoc 3 s (36 * s + 1), Nat.mul_assoc 3 (s * (36 * s + 1))]
    rw [h3f]; omega
  have h4 := greedy_one_mod_three_single_step.2 4 q3 m4 (by decide) hq3_pos h4m4 hm4_3
  have hlt1 : IsLowestTerms (2, q1) 2 q1 :=
    ⟨hq1_pos, hq1_pos, rfl, gcd_of_mul_eq_succ h2m2.symm (by decide)⟩
  have hlt2 : IsLowestTerms (3, q2) 3 q2 :=
    ⟨hq2_pos, hq2_pos, rfl, gcd_of_mul_eq_succ h3m3.symm (by decide)⟩
  have hlt3 : IsLowestTerms (4, q3) 4 q3 :=
    ⟨hq3_pos, hq3_pos, rfl, gcd_of_mul_eq_succ h4m4.symm (by decide)⟩
  exact ⟨hd1, hd2, hd3, h4.1, hs1, hs2, hs3, h4.2.2.1, hq1_id, h4m4, hm4_3, h4.2.1,
    hlt1, hlt2, hlt3⟩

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
  intro s d1 q1 d2 q2 m3 d3 q3 m4 d4
  have h4m4 : q3 + 1 = 4 * m4 := (one_mod_three_first_four_steps c Q hc hQ).2.2.2.2.2.2.2.2.2.1
  have hs_mod : s % 5 = (c % 5 * (c % 5)) % 5 := Nat.mul_mod c c 5
  have h36s_mod : (36 * s + 1) % 5 = (36 * (s % 5) + 1) % 5 := by
    rw [Nat.add_mod, Nat.mul_mod 36 s 5, Nat.add_mod (36 * (s % 5)) 1 5,
      Nat.mul_mod 36 (s % 5) 5, Nat.mod_mod]
  have h324_mod : (324 * s * s + 9 * s + 1) % 5 =
      (324 * (s % 5) * (s % 5) + 9 * (s % 5) + 1) % 5 := by
    have ht1 : (324 * s * s) % 5 = (324 * (s % 5) * (s % 5)) % 5 := by
      rw [Nat.mul_mod (324 * s) s 5, Nat.mul_mod 324 s 5,
        Nat.mul_mod (324 * (s % 5)) (s % 5) 5, Nat.mul_mod 324 (s % 5) 5, Nat.mod_mod]
    have ht2 : (9 * s) % 5 = (9 * (s % 5)) % 5 := by
      rw [Nat.mul_mod 9 s 5, Nat.mul_mod 9 (s % 5) 5, Nat.mod_mod]
    rw [Nat.add_mod (324 * s * s + 9 * s) 1 5, Nat.add_mod (324 * s * s) (9 * s) 5, ht1, ht2,
      ← Nat.add_mod (324 * (s % 5) * (s % 5)) (9 * (s % 5)) 5,
      ← Nat.add_mod (324 * (s % 5) * (s % 5) + 9 * (s % 5)) 1 5]
  have hm4_mod : m4 % 5 =
      (3 * (s % 5) * ((36 * (s % 5) + 1) % 5) *
        ((324 * (s % 5) * (s % 5) + 9 * (s % 5) + 1) % 5)) % 5 := by
    dsimp [m4]
    rw [Nat.mul_mod (3 * s * (36 * s + 1)) (324 * s * s + 9 * s + 1) 5, h324_mod,
      Nat.mul_mod (3 * s) (36 * s + 1) 5, h36s_mod, Nat.mul_mod 3 s 5,
      Nat.mul_mod (3 * (s % 5) * ((36 * (s % 5) + 1) % 5))
        ((324 * (s % 5) * (s % 5) + 9 * (s % 5) + 1) % 5) 5,
      Nat.mul_mod (3 * (s % 5)) ((36 * (s % 5) + 1) % 5) 5,
      Nat.mul_mod 3 (s % 5) 5, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
  have hc5 : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
  have hcases : (m4 % 5 = 0 ∧ (c % 5 = 0 ∨ c % 5 = 2 ∨ c % 5 = 3)) ∨
      (m4 % 5 = 4 ∧ (c % 5 = 1 ∨ c % 5 = 4)) := by
    rcases hc5 with h | h | h | h | h
    · left; refine ⟨?_, Or.inl h⟩; rw [h] at hs_mod; rw [hm4_mod, hs_mod]
    · right; refine ⟨?_, Or.inl h⟩; rw [h] at hs_mod; rw [hm4_mod, hs_mod]
    · left; refine ⟨?_, Or.inr (Or.inl h)⟩; rw [h] at hs_mod; rw [hm4_mod, hs_mod]
    · left; refine ⟨?_, Or.inr (Or.inr h)⟩; rw [h] at hs_mod; rw [hm4_mod, hs_mod]
    · right; refine ⟨?_, Or.inr h⟩; rw [h] at hs_mod; rw [hm4_mod, hs_mod]
  simp only [congrMod_iff_mod_eq]
  rcases hcases with ⟨hm0, hc023⟩ | ⟨hm4, hc14⟩
  · refine ⟨Or.inl (by omega), ⟨fun h => by omega, fun ⟨_, hd0⟩ => by dsimp [d4] at hd0; omega⟩,
      ⟨fun _ => by rcases hc023 with h | h | h <;> simp [h], fun _ => by omega⟩⟩
  · refine ⟨Or.inr (by omega), ⟨fun _ => ⟨by omega, by dsimp [d4]; omega⟩, fun _ => by omega⟩,
      ⟨fun h => by omega, fun h => by rcases hc14 with h1 | h4 <;> rcases h with h0 | h2 | h3 <;> omega⟩⟩

end GreedyEgyptianOneModThree
