import Mathlib
import Compressible.Energy

/-! # Main statement: a continuous isotropic rank-one convex function that is not quasiconvex -/

open Matrix MeasureTheory Set

namespace Morrey

theorem compressible_main :
    ∃ W : Matrix (Fin 3) (Fin 3) ℝ → ℝ, Continuous W ∧
      (∀ Q₁ Q₂ F : Matrix (Fin 3) (Fin 3) ℝ, Q₁ᵀ * Q₁ = 1 → det Q₁ = 1 → Q₂ᵀ * Q₂ = 1 →
        det Q₂ = 1 → W (Q₁ * F * Q₂) = W F) ∧
      (∀ (F : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ),
        ConvexOn ℝ univ fun s : ℝ => W (F + s • vecMulVec a b)) ∧
      ∃ φ : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ {x | ∀ i, 0 < x i ∧ x i < 1} ∧
        IntegrableOn (fun x => W (diagonal ![1, 2, 3]
          + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i)) (Icc 0 1) ∧
        ∫ x in Icc (0 : Fin 3 → ℝ) 1, W (diagonal ![1, 2, 3]
          + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i) < W (diagonal ![1, 2, 3]) := by
  obtain ⟨R₀, h0, h1, hconv⟩ := W_rankOne_convex
  obtain ⟨φ, ⟨c1, c2, c3⟩, -, hint, hlt⟩ := W_competitor h0 h1 one_pos
  exact ⟨W R₀, continuous_W h0 h1, fun Q₁ Q₂ F a b c d => W_iso R₀ ⟨a, b⟩ ⟨c, d⟩ F,
    fun F a b => hconv R₀ h0 le_rfl F a b, φ, c1, c2, c3, hint, hlt⟩

end Morrey
