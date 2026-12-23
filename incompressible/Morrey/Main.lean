import Mathlib
import Morrey.Line
import Morrey.Energy

/-!
# Isotropic incompressible hyperelasticity in 3D: rank-one convexity does not imply quasiconvexity

The statement below uses only Mathlib notions. Quasiconvexity is violated by a smooth
`ℤ³`-periodic perturbation of the affine map `F₀ x`, `F₀ = diag(1/4, 1, 4)`, whose total
gradient has determinant one everywhere.
-/

open Matrix MeasureTheory Set

namespace Morrey

theorem rankOneConvex_not_quasiconvex :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ → ℝ,
      -- 1. continuity, isotropy, nonnegativity, and the natural state
      (ContinuousOn N {F | det F = 1} ∧
        (∀ Q R F : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 → det Q = 1 → Rᵀ * R = 1 → det R = 1 →
          det F = 1 → N (Q * F * R) = N F) ∧
        (∀ F, det F = 1 → 0 ≤ N F) ∧
        (∀ F, det F = 1 → (N F = 0 ↔ Fᵀ * F = 1))) ∧
      -- 2. convexity along every rank-one line contained in `det = 1`
      (∀ (F : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ), det F = 1 → b ⬝ᵥ (F⁻¹ *ᵥ a) = 0 →
        ConvexOn ℝ univ (fun s : ℝ => N (F + s • vecMulVec a b))) ∧
      -- 3. a smooth periodic isochoric perturbation of `F₀ x` with strictly smaller mean energy
      (∃ φ : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧
        (∀ (x : Fin 3 → ℝ) (k : Fin 3 → ℤ), φ (x + fun i => (k i : ℝ)) = φ x) ∧
        (∀ x, det (diagonal ![1 / 4, 1, 4]
          + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i) = 1) ∧
        IntegrableOn (fun x => N (diagonal ![1 / 4, 1, 4]
          + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i)) (Icc 0 1) ∧
        ∫ x in Icc (0 : Fin 3 → ℝ) 1, N (diagonal ![1 / 4, 1, 4]
          + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i)
          < N (diagonal ![1 / 4, 1, 4])) := by
  obtain ⟨r₀, hr₀, hconv⟩ := N_rankOne_convex
  let r := min r₀ (1 / 10)
  have hr : 0 < r := by positivity
  have hr' : r ≤ 1 / 10 := min_le_right _ _
  obtain ⟨ε, hint, hlt⟩ := energy_lt hr hr'
  refine ⟨N r, ⟨(continuous_N hr hr').continuousOn, fun Q R F hQ hQd hR hRd _ =>
    N_isotropic r hQ hQd hR hRd F, fun F hF => N_nonneg r hF, fun F hF => N_eq_zero_iff hr hr' hF⟩,
    fun F a b hF hc => hconv r hr (min_le_left _ _) F a b hF ?_, φ ε, contDiff_φ ε, per_φ ε,
    fun x => ?_, hint, hlt⟩
  · rwa [Matrix.inv_def, hF, Ring.inverse_one, one_smul] at hc
  · exact (congrArg det (grad_φ ε x)).trans (det_gradU _ _ _)

end Morrey
