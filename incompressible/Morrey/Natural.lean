import Mathlib
import Morrey.Svd
import Morrey.Splice

/-! # Continuity, isotropy, and the natural state -/

open Matrix

namespace Morrey

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

theorem continuous_N {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) : Continuous (N r) := by
  have h1 : Continuous (frobSq) := by unfold frobSq; fun_prop
  have h2 : Continuous fun F : M3 => frobSq (adjugate F) := h1.comp (Continuous.matrix_adjugate continuous_id)
  have hc : Continuous fun F : M3 => (uF F, vF F) := by
    unfold uF vF uu vv; fun_prop
  exact (((continuous_W hr hr').comp hc).add_const 20).max (h1.sub continuous_const)

lemma frobSq_isotropic {Q R : M3} (hQ : Qᵀ * Q = 1) (hR : Rᵀ * R = 1) (F : M3) :
    frobSq (Q * F * R) = frobSq F := by
  have hRR : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  rw [frobSq_eq_trace, frobSq_eq_trace]
  calc trace ((Q * F * R)ᵀ * (Q * F * R)) = trace (Rᵀ * (Fᵀ * (Qᵀ * Q) * F * R)) := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = trace (Fᵀ * F * (R * Rᵀ)) := by
        rw [hQ, Matrix.mul_one, trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hRR, Matrix.mul_one]

lemma adjugate_of_rotation {Q : M3} (hQ : Qᵀ * Q = 1) (hd : det Q = 1) : adjugate Q = Qᵀ := by
  calc adjugate Q = Qᵀ * Q * adjugate Q := by rw [hQ, Matrix.one_mul]
    _ = Qᵀ := by rw [Matrix.mul_assoc, mul_adjugate, hd, one_smul, Matrix.mul_one]

theorem N_isotropic (r : ℝ) {Q R : M3} (hQ : Qᵀ * Q = 1) (hQd : det Q = 1) (hR : Rᵀ * R = 1)
    (hRd : det R = 1) (F : M3) : N r (Q * F * R) = N r F := by
  have h1 := frobSq_isotropic hQ hR F
  have h2 : frobSq (adjugate (Q * F * R)) = frobSq (adjugate F) := by
    rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_of_rotation hQ hQd,
      adjugate_of_rotation hR hRd, ← Matrix.mul_assoc]
    refine frobSq_isotropic ?_ ?_ _
    · rw [transpose_transpose]; exact mul_eq_one_comm.1 hR
    · rw [transpose_transpose]; exact mul_eq_one_comm.1 hQ
  simp only [N, uF, vF, h1, h2]

theorem N_nonneg (r : ℝ) {F : M3} (hF : det F = 1) : 0 ≤ N r F :=
  le_max_of_le_right (by linarith [three_le_frobSq hF])

theorem N_eq_zero_iff {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) {F : M3} (hF : det F = 1) :
    N r F = 0 ↔ Fᵀ * F = 1 := by
  constructor
  · intro h
    have : frobSq F - 3 ≤ N r F := le_max_right _ _
    exact transpose_mul_self_of_frobSq_le hF (by linarith)
  · intro h
    have m : frobSq F = 3 := by rw [frobSq_eq_trace, h]; simp
    have n : frobSq (adjugate F) = 3 := by
      rw [adjugate_of_rotation h hF, frobSq_eq_trace, transpose_transpose, mul_eq_one_comm.1 h]
      simp
    have hu : uF F = -(15 / 17) := by simp only [uF, uu, m, n]; norm_num
    have hv : vF F = 0 := by simp only [vF, vv, m, n]; norm_num
    have ha : |(-(15 / 17) : ℝ)| = 15 / 17 := by rw [abs_neg]; exact abs_of_pos (by norm_num)
    rw [N, hu, hv, m, W_eq_P hr hr' (Or.inl (by rw [ha]; linarith)), P, ha, abs_zero]
    rw [max_eq_right (by linarith)]; norm_num

end Morrey
