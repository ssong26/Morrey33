import Mathlib
import Morrey.Base
import Morrey.Spectral

/-! # Nonnegativity of the second derivative for diagonal stretches near the base point -/

open Filter Topology

namespace Morrey

/-- Reduction to edges and cross terms in the three sectors. -/
theorem D2_nonneg_of_edges {u v l₁ l₂ l₃ k₁ k₂ k₃ τ₁ τ₂ τ₃ : ℝ} (hτ : τ₁ + τ₂ + τ₃ = 0)
    (h12 : 0 ≤ Bil u v (l₁ + l₂) (k₁ + k₂) (2 * (l₁ ^ 2 - l₂ ^ 2)) (-2 * (k₁ ^ 2 - k₂ ^ 2))
      (l₁ + l₂) (k₁ + k₂) (2 * (l₁ ^ 2 - l₂ ^ 2)) (-2 * (k₁ ^ 2 - k₂ ^ 2)))
    (h13 : 0 ≤ Bil u v (l₁ + l₃) (k₁ + k₃) (2 * (l₁ ^ 2 - l₃ ^ 2)) (-2 * (k₁ ^ 2 - k₃ ^ 2))
      (l₁ + l₃) (k₁ + k₃) (2 * (l₁ ^ 2 - l₃ ^ 2)) (-2 * (k₁ ^ 2 - k₃ ^ 2)))
    (h23 : 0 ≤ Bil u v (l₂ + l₃) (k₂ + k₃) (2 * (l₂ ^ 2 - l₃ ^ 2)) (-2 * (k₂ ^ 2 - k₃ ^ 2))
      (l₂ + l₃) (k₂ + k₃) (2 * (l₂ ^ 2 - l₃ ^ 2)) (-2 * (k₂ ^ 2 - k₃ ^ 2)))
    (x1 : 0 ≤ Bil u v (l₁ + l₂) (k₁ + k₂) (2 * (l₁ ^ 2 - l₂ ^ 2)) (-2 * (k₁ ^ 2 - k₂ ^ 2))
      (l₁ + l₃) (k₁ + k₃) (2 * (l₁ ^ 2 - l₃ ^ 2)) (-2 * (k₁ ^ 2 - k₃ ^ 2)))
    (x2 : 0 ≤ Bil u v (l₁ + l₂) (k₁ + k₂) (2 * (l₁ ^ 2 - l₂ ^ 2)) (-2 * (k₁ ^ 2 - k₂ ^ 2))
      (l₂ + l₃) (k₂ + k₃) (-(2 * (l₂ ^ 2 - l₃ ^ 2))) (-(-2 * (k₂ ^ 2 - k₃ ^ 2))))
    (x3 : 0 ≤ Bil u v (l₁ + l₃) (k₁ + k₃) (2 * (l₁ ^ 2 - l₃ ^ 2)) (-2 * (k₁ ^ 2 - k₃ ^ 2))
      (l₂ + l₃) (k₂ + k₃) (2 * (l₂ ^ 2 - l₃ ^ 2)) (-2 * (k₂ ^ 2 - k₃ ^ 2))) :
    0 ≤ D2 u v ((l₁ * |τ₁| + l₂ * |τ₂| + l₃ * |τ₃|) ^ 2)
      ((k₁ * |τ₁| + k₂ * |τ₂| + k₃ * |τ₃|) ^ 2)
      (2 * (l₁ ^ 2 * τ₁ + l₂ ^ 2 * τ₂ + l₃ ^ 2 * τ₃))
      (-2 * (k₁ ^ 2 * τ₁ + k₂ ^ 2 * τ₂ + k₃ ^ 2 * τ₃)) := by
  -- the three sectors, for data `X, Y ≥ 0`
  have sec : ∀ {A B C X Y D : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ X → 0 ≤ Y →
      D = X ^ 2 * A + 2 * (X * Y) * B + Y ^ 2 * C → 0 ≤ D := by
    intro A B C X Y D hA hB hC hX hY e
    rw [e]; positivity
  have h1 : τ₁ = -τ₂ - τ₃ := by linarith
  have h3 : τ₃ = -τ₁ - τ₂ := by linarith
  have h2 : τ₂ = -τ₁ - τ₃ := by linarith
  rcases le_total 0 τ₁ with s1 | s1 <;> rcases le_total 0 τ₂ with s2 | s2 <;>
    rcases le_total 0 τ₃ with s3 | s3 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, s1, s2, s3]
  · -- all nonnegative, hence zero
    refine sec h12 x1 h13 s2 s3 ?_
    have e2 : τ₂ = 0 := by linarith
    have e3 : τ₃ = 0 := by linarith
    have e1 : τ₁ = 0 := by linarith
    subst e1 e2 e3; simp only [D2]; ring
  · refine sec h13 x3 h23 s1 s2 ?_
    rw [h3]; simp only [D2, Bil]; ring
  · refine sec h12 x2 h23 s1 s3 ?_
    rw [h2]; simp only [D2, Bil]; ring
  · refine sec h12 x1 h13 (neg_nonneg.2 s2) (neg_nonneg.2 s3) ?_
    rw [h1]; simp only [D2, Bil]; ring
  · refine sec h12 x1 h13 s2 s3 ?_
    rw [h1]; simp only [D2, Bil]; ring
  · refine sec h12 x2 h23 (neg_nonneg.2 s1) (neg_nonneg.2 s3) ?_
    rw [h2]; simp only [D2, Bil]; ring
  · refine sec h13 x3 h23 (neg_nonneg.2 s1) (neg_nonneg.2 s2) ?_
    rw [h3]; simp only [D2, Bil]; ring
  · refine sec h12 x1 h13 (neg_nonneg.2 s2) (neg_nonneg.2 s3) ?_
    have e2 : τ₂ = 0 := by linarith
    have e3 : τ₃ = 0 := by linarith
    have e1 : τ₁ = 0 := by linarith
    subst e1 e2 e3; simp only [D2]; ring

/-- Nonnegativity of the second derivative for diagonal data near the base point, stated with
the stretches `l`, their inverses `k`, and rank-one data `a, b` in the principal bases. -/
theorem D2_diag_nonneg : ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ ((1 / 16 : ℝ), (1 : ℝ), (16 : ℝ)) ∈ U ∧
    ∀ (l k a b : Fin 3 → ℝ), (∀ i, 0 < l i) → (∀ i, l i * k i = 1) → l 0 * l 1 * l 2 = 1 →
      (l 0 ^ 2, l 1 ^ 2, l 2 ^ 2) ∈ U → ∑ i, k i * (a i * b i) = 0 →
      0 ≤ D2 (uu (∑ i, l i ^ 2) (∑ i, k i ^ 2)) (vv (∑ i, l i ^ 2) (∑ i, k i ^ 2))
        ((∑ i, a i ^ 2) * ∑ i, b i ^ 2)
        ((∑ i, (k i * a i) ^ 2) * ∑ i, (k i * b i) ^ 2)
        (2 * ∑ i, l i * (a i * b i)) (-2 * ∑ i, k i ^ 3 * (a i * b i)) := by
  obtain ⟨O, hOs, hO, h0⟩ := eventually_nhds_iff.1 Base.eventually_signs
  let f : ℝ × ℝ × ℝ → ℝ × ℝ := fun w => (4 * √w.1 - 1, √w.2.2 / 4 - 1)
  have hf : Continuous f := by fun_prop
  refine ⟨f ⁻¹' O, hO.preimage hf, ?_, ?_⟩
  · have e1 : √(1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have e2 : √(16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have : f ((1 / 16 : ℝ), (1 : ℝ), (16 : ℝ)) = 0 := by
      simp only [f, e1, e2]; ext <;> norm_num
    rw [Set.mem_preimage, this]; exact h0
  intro l k a b hl hlk hdet hU hc
  have hw := hOs _ hU
  set w : ℝ × ℝ := f (l 0 ^ 2, l 1 ^ 2, l 2 ^ 2) with hwdef
  have w1 : 1 + w.1 = 4 * l 0 := by
    simp only [hwdef, f, Real.sqrt_sq (hl 0).le]; ring
  have w2 : 1 + w.2 = l 2 / 4 := by
    simp only [hwdef, f, Real.sqrt_sq (hl 2).le]; ring
  have k0 : k 0 = (l 0)⁻¹ := eq_inv_of_mul_eq_one_right (hlk 0)
  have k1' : k 1 = (l 1)⁻¹ := eq_inv_of_mul_eq_one_right (hlk 1)
  have k2' : k 2 = (l 2)⁻¹ := eq_inv_of_mul_eq_one_right (hlk 2)
  have n0 := (hl 0).ne'
  have n1 := (hl 1).ne'
  have n2 := (hl 2).ne'
  have E1 : Base.l1 w = l 0 := by simp only [Base.l1, w1]; ring
  have E3 : Base.l3 w = l 2 := by simp only [Base.l3, w2]; ring
  have E2 : Base.l2 w = l 1 := by
    simp only [Base.l2, w1, w2]; field_simp; linarith
  have F1 : Base.k1 w = k 0 := by simp only [Base.k1, w1, k0]; field_simp
  have F3 : Base.k3 w = k 2 := by simp only [Base.k3, w2, k2']; field_simp
  have F2 : Base.k2 w = k 1 := by
    simp only [Base.k2, w1, w2, k1']; field_simp; linarith
  have hu : Base.U w = uu (∑ i, l i ^ 2) (∑ i, k i ^ 2) := by
    simp only [Base.U, Base.mm, Base.nn, E1, E2, E3, F1, F2, F3, Fin.sum_univ_three]
  have hv : Base.V w = vv (∑ i, l i ^ 2) (∑ i, k i ^ 2) := by
    simp only [Base.V, Base.mm, Base.nn, E1, E2, E3, F1, F2, F3, Fin.sum_univ_three]
  simp only [hu, hv, Base.S12, Base.S13, Base.S23, Base.T12, Base.T13, Base.T23, Base.p12,
    Base.p13, Base.p23, Base.q12, Base.q13, Base.q23, E1, E2, E3, F1, F2, F3] at hw
  obtain ⟨ca, cb, h12, h13, h23, x1, x2, x3⟩ := hw
  generalize uu (∑ i, l i ^ 2) (∑ i, k i ^ 2) = u at *
  generalize vv (∑ i, l i ^ 2) (∑ i, k i ^ 2) = v at *
  have hkpos : ∀ i, 0 < k i := fun i => by
    by_contra h
    nlinarith [hl i, hlk i, not_lt.1 h]
  have hτ : k 0 * (a 0 * b 0) + k 1 * (a 1 * b 1) + k 2 * (a 2 * b 2) = 0 := by
    simpa only [Fin.sum_univ_three] using hc
  have key := D2_nonneg_of_edges hτ h12 h13 h23 x1 x2 x3
  have at1 : ∀ i, l i * |k i * (a i * b i)| = |a i * b i| := fun i => by
    rw [abs_mul, abs_of_pos (hkpos i), ← mul_assoc, hlk, one_mul]
  have at2 : ∀ i, k i * |k i * (a i * b i)| = |k i * a i * (k i * b i)| := fun i => by
    rw [show k i * a i * (k i * b i) = k i * (k i * (a i * b i)) by ring,
      abs_mul (k i) (k i * (a i * b i)),
      abs_of_pos (hkpos i)]
  have ap : ∀ i, l i ^ 2 * (k i * (a i * b i)) = l i * (a i * b i) := fun i => by
    linear_combination l i * (a i * b i) * hlk i
  rw [at1, at1, at1, at2, at2, at2, ap, ap, ap] at key
  have cs1 := sq_sum_abs_mul_le a b
  have cs2 := sq_sum_abs_mul_le (fun i => k i * a i) (fun i => k i * b i)
  simp only [Fin.sum_univ_three] at cs1 cs2 ⊢
  have m1 := mul_nonneg ca.le (sub_nonneg.2 cs1)
  have m2 := mul_nonneg cb.le (sub_nonneg.2 cs2)
  refine (add_nonneg key (add_nonneg m1 m2)).trans_eq ?_
  simp only [D2]
  ring

end Morrey
