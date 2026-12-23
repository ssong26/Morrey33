import Mathlib

/-! # Averages over the unit cube of `ℤ³`-periodic functions -/

open MeasureTheory Set Pointwise

namespace Morrey

/-- The closed unit cube. -/
def cube : Set (Fin 3 → ℝ) := Icc 0 1

/-- `ℤ³`-periodicity. -/
def Per {α : Type*} (f : (Fin 3 → ℝ) → α) : Prop :=
  ∀ (x : Fin 3 → ℝ) (k : Fin 3 → ℤ), f (x + fun i => (k i : ℝ)) = f x

lemma volume_cube : volume cube = 1 := by
  simp [cube, Real.volume_Icc_pi]

/-- Translation invariance of the average of a periodic function. -/
theorem integral_cube_shift {f : (Fin 3 → ℝ) → ℝ} (hf : Per f) (t : Fin 3 → ℝ) :
    ∫ x in cube, f (x + t) = ∫ x in cube, f x := by
  let b := Pi.basisFun ℝ (Fin 3)
  let D := ZSpan.fundamentalDomain b
  have hD : IsAddFundamentalDomain (Submodule.span ℤ (range b)).toAddSubgroup D volume :=
    ZSpan.isAddFundamentalDomain' b volume
  have hae : D =ᵐ[volume] cube := by
    have : D = Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1 := ZSpan.fundamentalDomain_pi_basisFun
    rw [this]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  have hinv : ∀ (g : (Submodule.span ℤ (range b)).toAddSubgroup) (x : Fin 3 → ℝ),
      f (g +ᵥ x) = f x := by
    rintro ⟨g, hg⟩ x
    have hg' : g ∈ Submodule.span ℤ (range b) := hg
    rw [Module.Basis.mem_span_iff_repr_mem] at hg'
    choose k hk using hg'
    have : g = fun i => (k i : ℝ) := by
      funext i; have := hk i; simpa [b] using this.symm
    change f (g + x) = f x
    rw [add_comm, this, hf]
  haveI : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range b)))
  have hD' := hD.vadd_of_comm t
  have h1 : ∫ x in t +ᵥ D, f x = ∫ x in D, f x := hD'.setIntegral_eq hD hinv
  have h2 : ∫ x in t +ᵥ D, f x = ∫ x in D, f (x + t) := by
    have hmp : MeasurePreserving (fun x : Fin 3 → ℝ => x + t) volume volume :=
      measurePreserving_add_right volume t
    have := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight t) f (t +ᵥ D)
    rw [← this]
    congr 2
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem]
  rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae, ← h2, h1]

/-- A periodic function changing sign under some translation has zero average. -/
theorem integral_cube_eq_zero {f : (Fin 3 → ℝ) → ℝ} (hf : Per f) (t : Fin 3 → ℝ)
    (h : ∀ x, f (x + t) = -f x) : ∫ x in cube, f x = 0 := by
  have := integral_cube_shift hf t
  simp only [h, integral_neg] at this
  linarith

/-- The two phases. -/
noncomputable def pY (x : Fin 3 → ℝ) : ℝ := 4 * Real.pi * (x 1 + 2 * x 2)
noncomputable def pX (ε : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  4 * Real.pi * (x 0 / 2 + x 1) + ε * Real.sin (pY x)

lemma pY_shift (x : Fin 3 → ℝ) (k : Fin 3 → ℤ) :
    pY (x + fun i => (k i : ℝ)) = pY x + (2 * k 1 + 4 * k 2 : ℤ) * (2 * Real.pi) := by
  simp only [pY, Pi.add_apply]; push_cast; ring

lemma pX_shift (ε : ℝ) (x : Fin 3 → ℝ) (k : Fin 3 → ℤ) :
    pX ε (x + fun i => (k i : ℝ)) = pX ε x + (k 0 + 2 * k 1 : ℤ) * (2 * Real.pi) := by
  simp only [pX, pY_shift, Real.sin_add_int_mul_two_pi, Pi.add_apply]; push_cast; ring

lemma mode_per (ε : ℝ) (m n : ℤ) (θ : ℝ) :
    Per fun x => Real.cos (m * pX ε x + n * pY x + θ) := by
  intro x k
  simp only [pX_shift, pY_shift]
  rw [← Real.cos_add_int_mul_two_pi (m * pX ε x + n * pY x + θ)
    (m * (k 0 + 2 * k 1) + n * (2 * k 1 + 4 * k 2))]
  congr 1; push_cast; ring

/-- Nontrivial Fourier modes in the phases have zero average. -/
theorem mode_avg (ε : ℝ) (m n : ℤ) (θ : ℝ) (h : m ≠ 0 ∨ n ≠ 0) :
    ∫ x in cube, Real.cos (m * pX ε x + n * pY x + θ) = 0 := by
  by_cases hm : m = 0
  · subst hm
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.resolve_left (by simp)
    refine integral_cube_eq_zero (mode_per ε 0 n θ) ![0, 0, 1 / (8 * n)] fun x => ?_
    rw [← Real.cos_add_pi]
    congr 1
    simp [pY]; field_simp; ring
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    refine integral_cube_eq_zero (mode_per ε m n θ) ![1 / (2 * m), 0, 0] fun x => ?_
    rw [← Real.cos_add_pi]
    congr 1
    simp [pX, pY]; field_simp; ring

lemma mode_cos (ε : ℝ) (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    ∫ x in cube, Real.cos (m * pX ε x + n * pY x) = 0 := by
  simpa using mode_avg ε m n 0 h

lemma mode_sin (ε : ℝ) (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    ∫ x in cube, Real.sin (m * pX ε x + n * pY x) = 0 := by
  have := mode_avg ε m n (-(Real.pi / 2)) h
  simpa [← sub_eq_add_neg, Real.cos_sub_pi_div_two] using this

end Morrey
