import Mathlib
import Morrey.Spectral

/-! # Ordered singular value decomposition for matrices of determinant one -/

open Matrix

namespace Morrey

lemma frobSq_eq_trace (A : Matrix (Fin 3) (Fin 3) ℝ) : frobSq A = trace (Aᵀ * A) := by
  simp only [frobSq, trace, diag_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]
  ring

lemma dot_iso {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (x y : Fin 3 → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, hQ,
    Matrix.one_mulVec]

/-- `F = Q diag(l) Vᵀ`, `F⁻¹ = V diag(k) Qᵀ`, with ordered positive `l` and `k = 1/l`. -/
theorem exists_svd (F : Matrix (Fin 3) (Fin 3) ℝ) (hF : det F = 1) :
    ∃ (Q V : Matrix (Fin 3) (Fin 3) ℝ) (l k : Fin 3 → ℝ),
      Qᵀ * Q = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < l i) ∧ (∀ i, l i * k i = 1) ∧ l 0 * l 1 * l 2 = 1 ∧
      l 0 ≤ l 1 ∧ l 1 ≤ l 2 ∧ F = Q * diagonal l * Vᵀ ∧ adjugate F = V * diagonal k * Qᵀ := by
  obtain ⟨V, μ, hV, hmono, hD⟩ := exists_sorted_spectral F
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have hdV : det V * det V = 1 := by
    have := congrArg det hV
    simpa [det_mul] using this
  have hprod : μ 0 * μ 1 * μ 2 = 1 := by
    have := congrArg det hD
    simp only [det_mul, det_transpose, hF, det_diagonal, Fin.prod_univ_three] at this
    linear_combination -this + hdV
  have hnn : ∀ i, 0 ≤ μ i := by
    intro i
    have h := congrFun (congrFun hD i) i
    rw [diagonal_apply_eq, show Vᵀ * (Fᵀ * F) * V = (F * V)ᵀ * (F * V) by
      simp only [transpose_mul, Matrix.mul_assoc]] at h
    rw [← h, Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => by simpa using mul_self_nonneg ((F * V) j i)
  have hpos : ∀ i, 0 < μ i := by
    intro i
    refine lt_of_le_of_ne (hnn i) fun h => ?_
    fin_cases i <;> simp at h <;> rw [← h] at hprod <;> norm_num at hprod
  let l : Fin 3 → ℝ := fun i => √(μ i)
  let k : Fin 3 → ℝ := fun i => (l i)⁻¹
  have hl : ∀ i, 0 < l i := fun i => Real.sqrt_pos.2 (hpos i)
  have hll : ∀ i, l i * l i = μ i := fun i => Real.mul_self_sqrt (hnn i)
  have hlk : ∀ i, l i * k i = 1 := fun i => mul_inv_cancel₀ (hl i).ne'
  have hkl : diagonal k * diagonal l = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [mul_comm]; exact hlk i
  have hlk' : diagonal l * diagonal k = (1 : Matrix (Fin 3) (Fin 3) ℝ) := mul_eq_one_comm.1 hkl
  have hμ : diagonal μ = diagonal l * diagonal l := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; exact (hll i).symm
  let Q := F * V * diagonal k
  have hQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = diagonal k * (Vᵀ * (Fᵀ * F) * V) * diagonal k := by
          simp only [Q, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = (diagonal k * diagonal l) * (diagonal l * diagonal k) := by
          rw [hD, hμ]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hkl, hlk', Matrix.mul_one]
  have hFe : F = Q * diagonal l * Vᵀ := by
    calc F = F * (V * Vᵀ) := by rw [hVV, Matrix.mul_one]
      _ = F * V * (diagonal k * diagonal l) * Vᵀ := by
          rw [hkl, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Q, Matrix.mul_assoc]
  refine ⟨Q, V, l, k, hQ, hV, hl, hlk, ?_, Real.sqrt_le_sqrt (hmono (by decide)),
    Real.sqrt_le_sqrt (hmono (by decide)), hFe, ?_⟩
  · have h1 : (l 0 * l 1 * l 2) ^ 2 = 1 := by
      rw [← hprod, ← hll, ← hll, ← hll]; ring
    have h2 : 0 < l 0 * l 1 * l 2 := mul_pos (mul_pos (hl 0) (hl 1)) (hl 2)
    nlinarith
  · have h1 : V * diagonal k * Qᵀ * F = 1 := by
      calc V * diagonal k * Qᵀ * F = V * diagonal k * Qᵀ * (Q * diagonal l * Vᵀ) := by rw [← hFe]
        _ = V * diagonal k * (Qᵀ * Q) * diagonal l * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (diagonal k * diagonal l) * Vᵀ := by
            rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hkl, Matrix.mul_one, hVV]
    calc adjugate F = (V * diagonal k * Qᵀ * F) * adjugate F := by rw [h1, Matrix.one_mul]
      _ = V * diagonal k * Qᵀ * (F * adjugate F) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_adjugate, hF, one_smul, Matrix.mul_one]

lemma frobSq_of_svd {Q V : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (hV : Vᵀ * V = 1)
    (l : Fin 3 → ℝ) : frobSq (Q * diagonal l * Vᵀ) = ∑ i, l i ^ 2 := by
  have e : (Q * diagonal l * Vᵀ)ᵀ * (Q * diagonal l * Vᵀ)
      = V * (diagonal l * diagonal l * Vᵀ) := by
    calc _ = V * diagonal l * (Qᵀ * Q) * diagonal l * Vᵀ := by
          simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [frobSq_eq_trace, e, trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one,
    diagonal_mul_diagonal, trace_diagonal]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

/-- `|F|² ≥ 3` on determinant one. -/
theorem three_le_frobSq {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : det F = 1) : 3 ≤ frobSq F := by
  obtain ⟨Q, V, l, k, hQ, hV, hl, hlk, hdet, h01, h12, hFe, -⟩ := exists_svd F hF
  rw [hFe, frobSq_of_svd hQ hV, Fin.sum_univ_three]
  have h0 := hl 0; have h1 := hl 1; have h2 := hl 2
  have hs : 3 ≤ l 0 + l 1 + l 2 := by
    by_contra h
    nlinarith [sq_nonneg (l 0 - l 1), sq_nonneg (l 1 - l 2), sq_nonneg (l 0 - l 2),
      mul_pos h0 h1, mul_pos h1 h2, mul_pos h0 h2, mul_pos (mul_pos h0 h1) h2]
  nlinarith [sq_nonneg (l 0 - 1), sq_nonneg (l 1 - 1), sq_nonneg (l 2 - 1)]

/-- Equality `|F|² = 3` forces `FᵀF = 1`. -/
theorem transpose_mul_self_of_frobSq_le {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : det F = 1)
    (h : frobSq F ≤ 3) : Fᵀ * F = 1 := by
  obtain ⟨Q, V, l, k, hQ, hV, hl, hlk, hdet, h01, h12, hFe, -⟩ := exists_svd F hF
  rw [hFe, frobSq_of_svd hQ hV, Fin.sum_univ_three] at h
  have h0 := hl 0; have h1 := hl 1; have h2 := hl 2
  have hs : 3 ≤ l 0 + l 1 + l 2 := by
    by_contra h
    nlinarith [sq_nonneg (l 0 - l 1), sq_nonneg (l 1 - l 2), sq_nonneg (l 0 - l 2),
      mul_pos h0 h1, mul_pos h1 h2, mul_pos h0 h2, mul_pos (mul_pos h0 h1) h2]
  have z : ∀ i, l i = 1 := by
    have e0 : (l 0 - 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (l 1 - 1), sq_nonneg (l 2 - 1)]
    have e1 : (l 1 - 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (l 0 - 1), sq_nonneg (l 2 - 1)]
    have e2 : (l 2 - 1) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (l 0 - 1), sq_nonneg (l 1 - 1)]
    have t : ∀ x : ℝ, (x - 1) ^ 2 ≤ 0 → x = 1 := fun x hx => by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hx (sq_nonneg _)); linarith
    intro i; fin_cases i
    · exact t _ e0
    · exact t _ e1
    · exact t _ e2
  have hl1 : diagonal l = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← diagonal_one]; congr 1; funext i; exact z i
  rw [hFe, hl1, Matrix.mul_one, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
  exact mul_eq_one_comm.1 hV

end Morrey
