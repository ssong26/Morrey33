import Mathlib

/-!
# Rank-one lines in 3 × 3 matrices: general lemmas, independent of numerical data
-/

open Matrix

namespace Morrey

/-- Squared Frobenius norm, written as the sum of squared entries. -/
def frobSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

lemma frobSq_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `frobSq` along an arbitrary line is a quadratic polynomial. -/
theorem frobSq_add_smul (A B : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) :
    frobSq (A + s • B) =
      frobSq A + s * (2 * ∑ i, ∑ j, A i j * B i j) + s ^ 2 * frobSq B := by
  simp only [frobSq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

theorem frobSq_vecMulVec (a b : Fin 3 → ℝ) :
    frobSq (vecMulVec a b) = (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
  simp only [frobSq, vecMulVec_apply, Fin.sum_univ_three]
  ring

/-- (a) The quadratic coefficient on a rank-one line is `(∑ aᵢ²)(∑ bⱼ²)`. -/
theorem frobSq_rankOne (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) (s : ℝ) :
    frobSq (A + s • vecMulVec a b) =
      frobSq A + s * (2 * ∑ i, ∑ j, A i j * (a i * b j))
        + s ^ 2 * ((∑ i, a i ^ 2) * (∑ j, b j ^ 2)) := by
  rw [frobSq_add_smul, frobSq_vecMulVec]
  simp only [vecMulVec_apply]

theorem convexOn_quadratic (c₀ c₁ c₂ : ℝ) (h : 0 ≤ c₂) :
    ConvexOn ℝ Set.univ (fun s : ℝ => c₀ + s * c₁ + s ^ 2 * c₂) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq hpq
  obtain rfl : q = 1 - p := by linarith
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg hp hq) (mul_nonneg h (sq_nonneg (x - y)))]

theorem convexOn_frobSq_line (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ConvexOn ℝ Set.univ (fun s : ℝ => frobSq (A + s • B)) := by
  simp only [frobSq_add_smul]
  exact convexOn_quadratic _ _ _ (frobSq_nonneg B)

/-- (a) Convexity on rank-one lines. -/
theorem convexOn_frobSq_rankOne (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    ConvexOn ℝ Set.univ (fun s : ℝ => frobSq (A + s • vecMulVec a b)) :=
  convexOn_frobSq_line A _

/-- The slope of the adjugate along the rank-one line through `A` in direction `a ⊗ b`. -/
noncomputable def adjSlope (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  adjugate (A + vecMulVec a b) - adjugate A

/-- (b) The adjugate is affine on rank-one lines. -/
theorem adjugate_rankOne (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) (s : ℝ) :
    adjugate (A + s • vecMulVec a b) = adjugate A + s • adjSlope A a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjSlope, adjugate_fin_three, vecMulVec_apply] <;> ring

theorem frobSq_adjugate_rankOne (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) (s : ℝ) :
    frobSq (adjugate (A + s • vecMulVec a b)) =
      frobSq (adjugate A) + s * (2 * ∑ i, ∑ j, adjugate A i j * adjSlope A a b i j)
        + s ^ 2 * frobSq (adjSlope A a b) := by
  rw [adjugate_rankOne, frobSq_add_smul]

/-- (b) The squared norm of the adjugate is convex on rank-one lines. -/
theorem convexOn_frobSq_adjugate_rankOne
    (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    ConvexOn ℝ Set.univ (fun s : ℝ => frobSq (adjugate (A + s • vecMulVec a b))) := by
  simp only [adjugate_rankOne]
  exact convexOn_frobSq_line _ _

/-- (c) The determinant is affine on rank-one lines, with explicit slope. -/
theorem det_rankOne (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) (s : ℝ) :
    det (A + s • vecMulVec a b) = det A + s * (b ⬝ᵥ (adjugate A *ᵥ a)) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

/-- (d) Cauchy–Schwarz with absolute values. -/
theorem sq_sum_abs_mul_le (a b : Fin 3 → ℝ) :
    (∑ i, |a i * b i|) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
  simpa only [abs_mul, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => |b i|)

end Morrey
