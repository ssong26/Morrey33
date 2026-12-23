import Mathlib
import Compressible.Main
import Compressible.PosDet
import Compressible.Smooth

/-!
# Final theorem: rank-one convexity does not imply quasiconvexity (3D, isotropic, compressible)

The base matrix is `F₀ = diag(1,2,3)` and `Ω = (0,1)³`. All notions are Mathlib notions.
-/

open Matrix MeasureTheory Set

namespace Morrey

theorem compressible_counterexample :
      -- Main statement: a continuous isotropic energy on all matrices, convex along every
      -- rank-one line, with a compactly supported smooth competitor of smaller energy.
      (∃ W : Matrix (Fin 3) (Fin 3) ℝ → ℝ, Continuous W ∧
        (∀ Q₁ Q₂ F : Matrix (Fin 3) (Fin 3) ℝ, Q₁ᵀ * Q₁ = 1 → det Q₁ = 1 → Q₂ᵀ * Q₂ = 1 →
          det Q₂ = 1 → W (Q₁ * F * Q₂) = W F) ∧
        (∀ (F : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ),
          ConvexOn ℝ univ fun s : ℝ => W (F + s • vecMulVec a b)) ∧
        ∃ φ : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
          tsupport φ ⊆ {x | ∀ i, 0 < x i ∧ x i < 1} ∧
          IntegrableOn (fun x => W (diagonal ![1, 2, 3]
            + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i)) (Icc 0 1) ∧
          ∫ x in Icc (0 : Fin 3 → ℝ) 1, W (diagonal ![1, 2, 3]
            + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i) < W (diagonal ![1, 2, 3])) ∧
      -- (i) An energy on positive determinant, vanishing exactly on rotations, blowing up as
      -- det → 0 and |F| → ∞, with competitors that are diffeomorphisms arbitrarily close to F₀ x.
      (∃ N : Matrix (Fin 3) (Fin 3) ℝ → ℝ, ContinuousOn N {F | 0 < det F} ∧
        (∀ F, 0 < det F → 0 ≤ N F) ∧
        (∀ Q₁ Q₂ F : Matrix (Fin 3) (Fin 3) ℝ, Q₁ᵀ * Q₁ = 1 → det Q₁ = 1 → Q₂ᵀ * Q₂ = 1 →
          det Q₂ = 1 → 0 < det F → N (Q₁ * F * Q₂) = N F) ∧
        (∀ (F : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ),
          ConvexOn ℝ {s : ℝ | 0 < det (F + s • vecMulVec a b)}
            fun s : ℝ => N (F + s • vecMulVec a b)) ∧
        (∀ F, 0 < det F → (N F = 0 ↔ Fᵀ * F = 1)) ∧
        (∀ C : ℝ, ∃ δ > 0, ∀ F, 0 < det F → det F < δ → C < N F) ∧
        (∀ C : ℝ, ∃ M : ℝ, ∀ F, 0 < det F → M < √(∑ i, ∑ j, F i j ^ 2) → C < N F) ∧
        ∀ ρ : ℝ, 0 < ρ → ∃ φ : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧
          HasCompactSupport φ ∧ tsupport φ ⊆ {x | ∀ i, 0 < x i ∧ x i < 1} ∧
          (∀ x, √(∑ i, ∑ j, (fderiv ℝ φ x (Pi.single j 1) i) ^ 2) < ρ) ∧
          (∀ x, 0 < det (diagonal ![1, 2, 3]
            + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i)) ∧
          (∃ w : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) w ∧
            (∀ x, w (diagonal ![1, 2, 3] *ᵥ x + φ x) = x) ∧
            ∀ y, diagonal ![1, 2, 3] *ᵥ w y + φ (w y) = y) ∧
          ((fun x => diagonal ![1, 2, 3] *ᵥ x + φ x) '' Icc 0 1
            = (fun x => diagonal ![1, 2, 3] *ᵥ x) '' Icc 0 1) ∧
          IntegrableOn (fun x => N (diagonal ![1, 2, 3]
            + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i)) (Icc 0 1) ∧
          ∫ x in Icc (0 : Fin 3 → ℝ) 1, N (diagonal ![1, 2, 3]
            + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i) < N (diagonal ![1, 2, 3])) ∧
      -- (ii) A smooth O(3) × O(3) invariant energy with uniformly strong rank-one convexity.
      (∃ V : Matrix (Fin 3) (Fin 3) ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) (fun G : Fin 3 → Fin 3 → ℝ => V (Matrix.of G)) ∧
        (∀ Q₁ Q₂ F : Matrix (Fin 3) (Fin 3) ℝ, Q₁ᵀ * Q₁ = 1 → Q₂ᵀ * Q₂ = 1 →
          V (Q₁ * F * Q₂) = V F) ∧
        (∃ μ > 0, ∀ (F : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ),
          μ * (∑ i, a i ^ 2) * (∑ j, b j ^ 2)
            ≤ iteratedDeriv 2 (fun s : ℝ => V (F + s • vecMulVec a b)) 0) ∧
        ∃ φ : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
          tsupport φ ⊆ {x | ∀ i, 0 < x i ∧ x i < 1} ∧
          IntegrableOn (fun x => V (diagonal ![1, 2, 3]
            + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i)) (Icc 0 1) ∧
          ∫ x in Icc (0 : Fin 3 → ℝ) 1, V (diagonal ![1, 2, 3]
            + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i) < V (diagonal ![1, 2, 3])) :=
  ⟨compressible_main, compressible_posdet, compressible_smooth⟩

end Morrey
