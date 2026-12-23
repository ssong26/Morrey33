import Mathlib
import Morrey.Main
import Morrey.Diffeo

/-!
# Final theorem: rank-one convexity does not imply quasiconvexity (3D, isotropic, incompressible)

Same function `N` in all six items. Item 4 is the failure of quasiconvexity in the usual sense:
a smooth diffeomorphism of `ℝ³` of determinant one which equals `F₀ x` outside a compact subset
of the open unit cube and has strictly smaller energy than the affine map. Item 5 is a coercivity
bound, and item 6 says that `N` depends only on `|F|²` and `|F⁻¹|²`.
-/

open Matrix MeasureTheory Set

namespace Morrey

theorem incompressible_counterexample :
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
          < N (diagonal ![1 / 4, 1, 4])) ∧
      -- 4. a smooth isochoric diffeomorphism with affine boundary values `F₀ x` and strictly
      -- smaller energy
      (∃ u : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) u ∧
        (Function.Bijective u ∧ ∃ w : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) w ∧
          (∀ x, w (u x) = x) ∧ ∀ y, u (w y) = y) ∧
        (∃ K : Set (Fin 3 → ℝ), IsCompact K ∧ (∀ x ∈ K, ∀ i, 0 < x i ∧ x i < 1) ∧
          ∀ x, x ∉ K → u x = diagonal ![1 / 4, 1, 4] *ᵥ x) ∧
        (∀ x, det (Matrix.of fun i j => fderiv ℝ u x (Pi.single j 1) i) = 1) ∧
        IntegrableOn (fun x => N (Matrix.of fun i j => fderiv ℝ u x (Pi.single j 1) i))
          (Icc 0 1) ∧
        ∫ x in Icc (0 : Fin 3 → ℝ) 1, N (Matrix.of fun i j => fderiv ℝ u x (Pi.single j 1) i)
          < N (diagonal ![1 / 4, 1, 4])) ∧
      -- 5. quadratic lower bound
      (∀ F : Matrix (Fin 3) (Fin 3) ℝ, det F = 1 → (∑ i, ∑ j, F i j ^ 2) - 3 ≤ N F) ∧
      -- 6. on `det = 1`, `N` is a function of `|F|²` and `|F⁻¹|²` only
      (∃ g : ℝ → ℝ → ℝ, ∀ F : Matrix (Fin 3) (Fin 3) ℝ, det F = 1 →
        N F = g (∑ i, ∑ j, F i j ^ 2) (∑ i, ∑ j, F⁻¹ i j ^ 2)) := by
  obtain ⟨r₀, hr₀, hconv⟩ := N_rankOne_convex
  let r := min r₀ (1 / 10)
  have hr : 0 < r := by positivity
  have hr' : r ≤ 1 / 10 := min_le_right _ _
  obtain ⟨ε, hint, hlt⟩ := energy_lt hr hr'
  refine ⟨N r, ⟨(continuous_N hr hr').continuousOn, fun Q R F hQ hQd hR hRd _ =>
    N_isotropic r hQ hQd hR hRd F, fun F hF => N_nonneg r hF, fun F hF => N_eq_zero_iff hr hr' hF⟩,
    fun F a b hF hc => hconv r hr (min_le_left _ _) F a b hF ?_, ⟨φ ε, contDiff_φ ε, per_φ ε,
    fun x => ?_, hint, hlt⟩,
    boundary_diffeo_energy_lt hr hr', fun F _ => le_max_right _ _,
    fun m n => max (W r (uu m n) (vv m n) + 20) (m - 3), fun F hF => ?_⟩
  · rwa [Matrix.inv_def, hF, Ring.inverse_one, one_smul] at hc
  · exact (congrArg det (grad_φ ε x)).trans (det_gradU _ _ _)
  · rw [Matrix.inv_def, hF, Ring.inverse_one, one_smul]; rfl

end Morrey
