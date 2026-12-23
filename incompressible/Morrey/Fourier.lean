import Mathlib
import Morrey.Cube
import Morrey.Expansion

/-! # Averages of the expansion coefficients

Generated Fourier decompositions; every identity is checked by Lean. -/

open MeasureTheory

namespace Morrey

/-- Trigonometric polynomials given by lists `(α, β, m, n)`. -/
noncomputable def TP : List (ℝ × ℝ × ℤ × ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (α, β, m, n) :: l, X, Y =>
    (α * Real.cos ((m : ℝ) * X + (n : ℝ) * Y) + β * Real.sin ((m : ℝ) * X + (n : ℝ) * Y)) + TP l X Y

def TPok : List (ℝ × ℝ × ℤ × ℤ) → Prop
  | [] => True
  | (_, _, m, n) :: l => (m ≠ 0 ∨ n ≠ 0) ∧ TPok l

lemma continuous_phases (ε : ℝ) : Continuous (pX ε) ∧ Continuous pY := by
  have h : Continuous pY := by unfold pY; fun_prop
  exact ⟨by unfold pX; fun_prop, h⟩

lemma continuous_TP (ε : ℝ) : ∀ l, Continuous fun x => TP l (pX ε x) (pY x)
  | [] => by simp only [TP]; exact continuous_const
  | (α, β, m, n) :: l => by
    have h1 := (continuous_phases ε).1
    have h2 := (continuous_phases ε).2
    have h3 := continuous_TP ε l
    simp only [TP]
    fun_prop

theorem avg_TP (ε : ℝ) : ∀ l, TPok l → ∫ x in cube, TP l (pX ε x) (pY x) = 0
  | [], _ => by simp [TP]
  | (α, β, m, n) :: l, h => by
    have h1 := (continuous_phases ε).1
    have h2 := (continuous_phases ε).2
    have ih := avg_TP ε l h.2
    have i1 : IntegrableOn (fun x => α * Real.cos ((m : ℝ) * pX ε x + (n : ℝ) * pY x)) cube :=
      (show Continuous _ by fun_prop).integrableOn_Icc
    have i2 : IntegrableOn (fun x => β * Real.sin ((m : ℝ) * pX ε x + (n : ℝ) * pY x)) cube :=
      (show Continuous _ by fun_prop).integrableOn_Icc
    have i12 : IntegrableOn (fun x => α * Real.cos ((m : ℝ) * pX ε x + (n : ℝ) * pY x)
        + β * Real.sin ((m : ℝ) * pX ε x + (n : ℝ) * pY x)) cube := i1.add i2
    simp only [TP]
    rw [integral_add i12 (continuous_TP ε l).integrableOn_Icc, ih, integral_add i1 i2,
      integral_const_mul, integral_const_mul, mode_cos ε m n h.1, mode_sin ε m n h.1]
    simp

lemma cs_0 (X : ℝ) : Real.cos (((0 : ℤ) : ℝ) * X) = (1) ∧
    Real.sin (((0 : ℤ) : ℝ) * X) = 0 := by simp

lemma cs_1 (X : ℝ) : Real.cos (((1 : ℤ) : ℝ) * X) = (1) * (Real.cos X) ∧
    Real.sin (((1 : ℤ) : ℝ) * X) = (1) * (Real.sin X) := by
  have e : (((1 : ℤ) : ℝ)) * X = (((0 : ℤ) : ℝ)) * X + X := by push_cast; ring
  constructor
  · rw [e, Real.cos_add, (cs_0 X).1, (cs_0 X).2]; ring
  · rw [e, Real.sin_add, (cs_0 X).1, (cs_0 X).2]; ring

lemma cs_m1 (X : ℝ) : Real.cos (((-1 : ℤ) : ℝ) * X) = (1) * (Real.cos X) ∧
    Real.sin (((-1 : ℤ) : ℝ) * X) = -((1) * (Real.sin X)) := by
  have e : (((-1 : ℤ) : ℝ)) * X = -((((1 : ℤ) : ℝ)) * X) := by push_cast; ring
  rw [e, Real.cos_neg, Real.sin_neg, (cs_1 X).1, (cs_1 X).2]; exact ⟨rfl, rfl⟩

lemma cs_2 (X : ℝ) : Real.cos (((2 : ℤ) : ℝ) * X) = (-(1)) * (Real.sin X) ^ 2 + (1) * (Real.cos X) ^ 2 ∧
    Real.sin (((2 : ℤ) : ℝ) * X) = (2) * (Real.cos X) * (Real.sin X) := by
  have e : (((2 : ℤ) : ℝ)) * X = (((1 : ℤ) : ℝ)) * X + X := by push_cast; ring
  constructor
  · rw [e, Real.cos_add, (cs_1 X).1, (cs_1 X).2]; ring
  · rw [e, Real.sin_add, (cs_1 X).1, (cs_1 X).2]; ring

lemma cs_m2 (X : ℝ) : Real.cos (((-2 : ℤ) : ℝ) * X) = (-(1)) * (Real.sin X) ^ 2 + (1) * (Real.cos X) ^ 2 ∧
    Real.sin (((-2 : ℤ) : ℝ) * X) = -((2) * (Real.cos X) * (Real.sin X)) := by
  have e : (((-2 : ℤ) : ℝ)) * X = -((((2 : ℤ) : ℝ)) * X) := by push_cast; ring
  rw [e, Real.cos_neg, Real.sin_neg, (cs_2 X).1, (cs_2 X).2]; exact ⟨rfl, rfl⟩

lemma cs_3 (X : ℝ) : Real.cos (((3 : ℤ) : ℝ) * X) = (-(3)) * (Real.cos X) * (Real.sin X) ^ 2 + (1) * (Real.cos X) ^ 3 ∧
    Real.sin (((3 : ℤ) : ℝ) * X) = (-(1)) * (Real.sin X) ^ 3 + (3) * (Real.cos X) ^ 2 * (Real.sin X) := by
  have e : (((3 : ℤ) : ℝ)) * X = (((2 : ℤ) : ℝ)) * X + X := by push_cast; ring
  constructor
  · rw [e, Real.cos_add, (cs_2 X).1, (cs_2 X).2]; ring
  · rw [e, Real.sin_add, (cs_2 X).1, (cs_2 X).2]; ring

lemma cs_m3 (X : ℝ) : Real.cos (((-3 : ℤ) : ℝ) * X) = (-(3)) * (Real.cos X) * (Real.sin X) ^ 2 + (1) * (Real.cos X) ^ 3 ∧
    Real.sin (((-3 : ℤ) : ℝ) * X) = -((-(1)) * (Real.sin X) ^ 3 + (3) * (Real.cos X) ^ 2 * (Real.sin X)) := by
  have e : (((-3 : ℤ) : ℝ)) * X = -((((3 : ℤ) : ℝ)) * X) := by push_cast; ring
  rw [e, Real.cos_neg, Real.sin_neg, (cs_3 X).1, (cs_3 X).2]; exact ⟨rfl, rfl⟩

lemma cs_4 (X : ℝ) : Real.cos (((4 : ℤ) : ℝ) * X) = (1) * (Real.sin X) ^ 4 + (-(6)) * (Real.cos X) ^ 2 * (Real.sin X) ^ 2 + (1) * (Real.cos X) ^ 4 ∧
    Real.sin (((4 : ℤ) : ℝ) * X) = (-(4)) * (Real.cos X) * (Real.sin X) ^ 3 + (4) * (Real.cos X) ^ 3 * (Real.sin X) := by
  have e : (((4 : ℤ) : ℝ)) * X = (((3 : ℤ) : ℝ)) * X + X := by push_cast; ring
  constructor
  · rw [e, Real.cos_add, (cs_3 X).1, (cs_3 X).2]; ring
  · rw [e, Real.sin_add, (cs_3 X).1, (cs_3 X).2]; ring

lemma cs_m4 (X : ℝ) : Real.cos (((-4 : ℤ) : ℝ) * X) = (1) * (Real.sin X) ^ 4 + (-(6)) * (Real.cos X) ^ 2 * (Real.sin X) ^ 2 + (1) * (Real.cos X) ^ 4 ∧
    Real.sin (((-4 : ℤ) : ℝ) * X) = -((-(4)) * (Real.cos X) * (Real.sin X) ^ 3 + (4) * (Real.cos X) ^ 3 * (Real.sin X)) := by
  have e : (((-4 : ℤ) : ℝ)) * X = -((((4 : ℤ) : ℝ)) * X) := by push_cast; ring
  rw [e, Real.cos_neg, Real.sin_neg, (cs_4 X).1, (cs_4 X).2]; exact ⟨rfl, rfl⟩

/-- The functions `a, b, q, t` of the phases. -/
noncomputable def fa (w : ℝ × ℝ) : ℝ := Real.cos w.1
noncomputable def fb (w : ℝ × ℝ) : ℝ := 152 * Real.sin (w.1 - w.2) * Real.sin w.1
noncomputable def fq (w : ℝ × ℝ) : ℝ := Real.cos (w.1 - w.2)
noncomputable def ft (w : ℝ × ℝ) : ℝ := Real.cos w.2

noncomputable def L1 : List (ℝ × ℝ × ℤ × ℤ) := [(-(255/8), 0, 0, 1), (-(255/8), 0, 1, 0)]
lemma L1_ok : TPok L1 := by simp [TPok, L1]

set_option maxHeartbeats 4000000 in
theorem fourier1 (w : ℝ × ℝ) : (-(255/8)) * ft w + (-(255/8)) * fa w = 0 + TP L1 w.1 w.2 := by
  have hX := Real.sin_sq_add_cos_sq w.1
  have hY := Real.sin_sq_add_cos_sq w.2
  simp only [L1, TP, fa, fb, fq, ft, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, (cs_0 w.1).1, (cs_0 w.1).2, (cs_1 w.1).1, (cs_1 w.1).2, (cs_0 w.2).1, (cs_0 w.2).2, (cs_1 w.2).1, (cs_1 w.2).2]
  linear_combination (0) * hX + (0) * hY

noncomputable def L2 : List (ℝ × ℝ × ℤ × ℤ) := [(1240897/128, 0, 1, -1), (577/128, 0, 1, 1)]
lemma L2_ok : TPok L2 := by simp [TPok, L2]

set_option maxHeartbeats 4000000 in
theorem fourier2 (w : ℝ × ℝ) : (9690) * fq w + (577/64) * fa w * ft w = 0 + TP L2 w.1 w.2 := by
  have hX := Real.sin_sq_add_cos_sq w.1
  have hY := Real.sin_sq_add_cos_sq w.2
  simp only [L2, TP, fa, fb, fq, ft, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, (cs_1 w.1).1, (cs_1 w.1).2, (cs_m1 w.2).1, (cs_m1 w.2).2, (cs_1 w.2).1, (cs_1 w.2).2]
  linear_combination (0) * hX + (0) * hY

noncomputable def L3 : List (ℝ × ℝ × ℤ × ℤ) := [(-(72979/16), 0, 0, 1), (-(34219/16), 0, 1, -2), (-(34219/16), 0, 1, 0), (4541/16, 0, 2, -1)]
lemma L3_ok : TPok L3 := by simp [TPok, L3]

set_option maxHeartbeats 4000000 in
theorem fourier3 (w : ℝ × ℝ) : (-(255/8)) * fb w + (-(34219/8)) * fq w * ft w + (-(34219/8)) * fa w * fq w = 0 + TP L3 w.1 w.2 := by
  have hX := Real.sin_sq_add_cos_sq w.1
  have hY := Real.sin_sq_add_cos_sq w.2
  simp only [L3, TP, fa, fb, fq, ft, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, (cs_0 w.1).1, (cs_0 w.1).2, (cs_1 w.1).1, (cs_1 w.1).2, (cs_2 w.1).1, (cs_2 w.1).2, (cs_m2 w.2).1, (cs_m2 w.2).2, (cs_m1 w.2).1, (cs_m1 w.2).2, (cs_0 w.2).1, (cs_0 w.2).2, (cs_1 w.2).1, (cs_1 w.2).2]
  linear_combination ((-(72979/16)) * (Real.cos w.2)) * hX + ((-(34219/16)) * (Real.cos w.1)) * hY

noncomputable def L4 : List (ℝ × ℝ × ℤ × ℤ) := [(-(18471117097/66585600), 0, 0, 2), (63493/4608, 0, 0, 4), (-(1037033/7398400), 0, 1, -3), (-(3111099/3699200), 0, 1, -1), (-(3111099/3699200), 0, 1, 1), (-(1037033/7398400), 0, 1, 3), (-(37851433979/44390400), 0, 2, -2), (-(64094737897/66585600), 0, 2, 0), (687478981/44390400, 0, 2, 2), (-(1037033/7398400), 0, 3, -1), (-(1037033/7398400), 0, 3, 1), (63493/4608, 0, 4, 0)]
lemma L4_ok : TPok L4 := by simp [TPok, L4]

set_option maxHeartbeats 4000000 in
theorem fourier4 (w : ℝ × ℝ) : (361) * fq w ^ 2 + (577/64) * fb w * ft w + (-(56487/20)) * fa w * fq w * ft w + (63493/576) * ft w ^ 4 + (-(1037033/924800)) * fa w * ft w ^ 3 + (687478981/5548800) * fa w ^ 2 * ft w ^ 2 + (-(1037033/924800)) * fa w ^ 3 * ft w + (63493/576) * fa w ^ 4 = -(1539156199/22195200) + TP L4 w.1 w.2 := by
  have hX := Real.sin_sq_add_cos_sq w.1
  have hY := Real.sin_sq_add_cos_sq w.2
  simp only [L4, TP, fa, fb, fq, ft, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, (cs_0 w.1).1, (cs_0 w.1).2, (cs_1 w.1).1, (cs_1 w.1).2, (cs_2 w.1).1, (cs_2 w.1).2, (cs_3 w.1).1, (cs_3 w.1).2, (cs_4 w.1).1, (cs_4 w.1).2, (cs_m3 w.2).1, (cs_m3 w.2).2, (cs_m2 w.2).1, (cs_m2 w.2).2, (cs_m1 w.2).1, (cs_m1 w.2).2, (cs_0 w.2).1, (cs_0 w.2).2, (cs_1 w.2).1, (cs_1 w.2).2, (cs_2 w.2).1, (cs_2 w.2).2, (cs_3 w.2).1, (cs_3 w.2).2, (cs_4 w.2).1, (cs_4 w.2).2]
  linear_combination ((-(7223579083/7398400)) + (26594444699/22195200) * (Real.sin w.2) ^ 2 + (11833769701/22195200) * (Real.cos w.2) ^ 2 + (-(63493/4608)) * (Real.sin w.1) ^ 2 + (-(3111099/3699200)) * (Real.cos w.1) * (Real.cos w.2) + (444451/4608) * (Real.cos w.1) ^ 2) * hX + ((1393189/1536) + (-(63493/4608)) * (Real.sin w.2) ^ 2 + (444451/4608) * (Real.cos w.2) ^ 2 + (-(3111099/3699200)) * (Real.cos w.1) * (Real.cos w.2) + (-(22588211099/11097600)) * (Real.cos w.1) ^ 2) * hY

end Morrey
