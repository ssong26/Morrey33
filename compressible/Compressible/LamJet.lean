import Mathlib
import Compressible.Rot
import Compressible.Jet

/-! # Second-order expansion of the signed singular values along a rank-one line

The line starts at a diagonal matrix with distinct positive entries. No smoothness of singular
values is used: an explicit approximate root of the characteristic polynomial is compared with
the true roots. -/

open Matrix Filter Topology

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- Sum of the squares of the `2 × 2` minors. -/
def min2 (F : M3) : ℝ :=
  (F 0 0 * F 1 1 - F 0 1 * F 1 0) ^ 2 + (F 0 0 * F 1 2 - F 0 2 * F 1 0) ^ 2
  + (F 0 1 * F 1 2 - F 0 2 * F 1 1) ^ 2 + (F 0 0 * F 2 1 - F 0 1 * F 2 0) ^ 2
  + (F 0 0 * F 2 2 - F 0 2 * F 2 0) ^ 2 + (F 0 1 * F 2 2 - F 0 2 * F 2 1) ^ 2
  + (F 1 0 * F 2 1 - F 1 1 * F 2 0) ^ 2 + (F 1 0 * F 2 2 - F 1 2 * F 2 0) ^ 2
  + (F 1 1 * F 2 2 - F 1 2 * F 2 1) ^ 2

lemma chi_expand (F : M3) (y : ℝ) : det (y • (1 : M3) - Fᵀ * F) =
    y * y * y + -1 * (frobSq F * (y * y)) + min2 F * y + -1 * (det F * det F) := by
  simp [det_fin_three, Matrix.mul_apply, Fin.sum_univ_three, frobSq, min2, Matrix.one_apply]
  ring

/-- Product form of the characteristic polynomial. -/
lemma lam_chi (F : M3) (y : ℝ) :
    y * y * y + -1 * (frobSq F * (y * y)) + min2 F * y + -1 * (det F * det F)
      = (y - lam F 0 ^ 2) * (y - lam F 1 ^ 2) * (y - lam F 2 ^ 2) := by
  rw [← chi_expand]; exact (lam_spec F).2.2.1 y

/-- `a_i² b_j² + a_j² b_i²`. -/
def uu (a b : E3) (i j : Fin 3) : ℝ := (a i * b j) ^ 2 + (a j * b i) ^ 2

section line
variable (l a b : E3) (t : ℝ)

lemma frob_line : frobSq (diagonal l + t • vecMulVec a b) =
    (l 0 ^ 2 + l 1 ^ 2 + l 2 ^ 2)
    + t * (2 * (l 0 * (a 0 * b 0) + l 1 * (a 1 * b 1) + l 2 * (a 2 * b 2)))
    + t ^ 2 * ((a 0 * b 0) ^ 2 + (a 1 * b 1) ^ 2 + (a 2 * b 2) ^ 2
      + uu a b 0 1 + uu a b 0 2 + uu a b 1 2) := by
  simp [frobSq, Fin.sum_univ_three, vecMulVec_apply, uu]; ring

lemma min2_line : min2 (diagonal l + t • vecMulVec a b) =
    ((l 0 * l 1) ^ 2 + (l 0 * l 2) ^ 2 + (l 1 * l 2) ^ 2)
    + t * (2 * (l 0 * l 1 * (l 0 * (a 1 * b 1) + l 1 * (a 0 * b 0))
      + l 0 * l 2 * (l 0 * (a 2 * b 2) + l 2 * (a 0 * b 0))
      + l 1 * l 2 * (l 1 * (a 2 * b 2) + l 2 * (a 1 * b 1))))
    + t ^ 2 * ((l 0 * (a 1 * b 1) + l 1 * (a 0 * b 0)) ^ 2
      + (l 0 * (a 2 * b 2) + l 2 * (a 0 * b 0)) ^ 2
      + (l 1 * (a 2 * b 2) + l 2 * (a 1 * b 1)) ^ 2
      + l 0 ^ 2 * uu a b 1 2 + l 1 ^ 2 * uu a b 0 2 + l 2 ^ 2 * uu a b 0 1) := by
  simp [min2, vecMulVec_apply, uu]; ring

lemma det_line : det (diagonal l + t • vecMulVec a b) =
    l 0 * l 1 * l 2 + t * (a 0 * b 0 * (l 1 * l 2) + a 1 * b 1 * (l 0 * l 2)
      + a 2 * b 2 * (l 0 * l 1)) + t ^ 2 * 0 := by
  simp [det_fin_three, vecMulVec_apply]; ring
end line

/-- Second coefficient of a singular value. -/
noncomputable def mm (li lj lk pi pj pk uij uik : ℝ) : ℝ :=
  ((li * uij + 2 * lj * (pi * pj)) / (li ^ 2 - lj ^ 2)
    + (li * uik + 2 * lk * (pi * pk)) / (li ^ 2 - lk ^ 2)) / 2

/-- The approximate root has residual `o(t²)`. -/
lemma residual {li lj lk : ℝ} (pi pj pk uij uik ujk : ℝ) (h1 : li ^ 2 - lj ^ 2 ≠ 0)
    (h2 : li ^ 2 - lk ^ 2 ≠ 0) {X I1 I2 I3 : ℝ → ℝ}
    (hX : J2 X li pi (mm li lj lk pi pj pk uij uik))
    (hI1 : J2 I1 (li ^ 2 + lj ^ 2 + lk ^ 2) (2 * (li * pi + lj * pj + lk * pk))
      (pi ^ 2 + pj ^ 2 + pk ^ 2 + uij + uik + ujk))
    (hI2 : J2 I2 ((li * lj) ^ 2 + (li * lk) ^ 2 + (lj * lk) ^ 2)
      (2 * (li * lj * (li * pj + lj * pi) + li * lk * (li * pk + lk * pi)
        + lj * lk * (lj * pk + lk * pj)))
      ((li * pj + lj * pi) ^ 2 + (li * pk + lk * pi) ^ 2 + (lj * pk + lk * pj) ^ 2
        + li ^ 2 * ujk + lj ^ 2 * uik + lk ^ 2 * uij))
    (hI3 : J2 I3 (li * lj * lk) (pi * (lj * lk) + pj * (li * lk) + pk * (li * lj)) 0) :
    J2 (fun t => X t ^ 2 * X t ^ 2 * X t ^ 2 + -1 * (I1 t * (X t ^ 2 * X t ^ 2))
      + I2 t * X t ^ 2 + -1 * (I3 t * I3 t)) 0 0 0 := by
  have hY := hX.mul hX
  have hY2 := hY.mul hY
  refine ((((hY2.mul hY).add (J2.smul (-1) (hI1.mul hY2))).add (hI2.mul hY)).add
    (J2.smul (-1) (hI3.mul hI3))).congr (fun t => by ring) (by ring) (by ring) ?_
  obtain ⟨m, hm⟩ : ∃ m, m = mm li lj lk pi pj pk uij uik := ⟨_, rfl⟩
  have e : 2 * m * ((li ^ 2 - lj ^ 2) * (li ^ 2 - lk ^ 2)) =
      (li * uij + 2 * lj * (pi * pj)) * (li ^ 2 - lk ^ 2)
      + (li * uik + 2 * lk * (pi * pk)) * (li ^ 2 - lj ^ 2) := by
    rw [hm, mm]; field_simp
  rw [← hm]
  linear_combination li * e

lemma lam_jet_aux {li lj lk : ℝ} (pi pj pk uij uik ujk : ℝ) (h0 : li ≠ 0)
    (h1 : li ^ 2 - lj ^ 2 ≠ 0) (h2 : li ^ 2 - lk ^ 2 ≠ 0) {I1 I2 I3 mi mj mk : ℝ → ℝ}
    (hI1 : J2 I1 (li ^ 2 + lj ^ 2 + lk ^ 2) (2 * (li * pi + lj * pj + lk * pk))
      (pi ^ 2 + pj ^ 2 + pk ^ 2 + uij + uik + ujk))
    (hI2 : J2 I2 ((li * lj) ^ 2 + (li * lk) ^ 2 + (lj * lk) ^ 2)
      (2 * (li * lj * (li * pj + lj * pi) + li * lk * (li * pk + lk * pi)
        + lj * lk * (lj * pk + lk * pj)))
      ((li * pj + lj * pi) ^ 2 + (li * pk + lk * pi) ^ 2 + (lj * pk + lk * pj) ^ 2
        + li ^ 2 * ujk + lj ^ 2 * uik + lk ^ 2 * uij))
    (hI3 : J2 I3 (li * lj * lk) (pi * (lj * lk) + pj * (li * lk) + pk * (li * lj)) 0)
    (ci : ContinuousAt mi 0) (cj : ContinuousAt mj 0) (ck : ContinuousAt mk 0)
    (ei : mi 0 = li) (ej : mj 0 = lj) (ek : mk 0 = lk)
    (hp : ∀ t y, y * y * y + -1 * (I1 t * (y * y)) + I2 t * y + -1 * (I3 t * I3 t)
      = (y - mi t ^ 2) * (y - mj t ^ 2) * (y - mk t ^ 2)) :
    J2 mi li pi (mm li lj lk pi pj pk uij uik) := by
  obtain ⟨X, hX⟩ : ∃ X, J2 X li pi (mm li lj lk pi pj pk uij uik) := ⟨_, J2.poly _ _ _⟩
  have cX := hX.continuousAt
  have hr := residual pi pj pk uij uik ujk h1 h2 hX hI1 hI2 hI3
  have X0 : X 0 = li := hX.eq_zero
  refine J2.of_root hX (v := fun t => (X t + mi t) * ((X t ^ 2 - mj t ^ 2) * (X t ^ 2 - mk t ^ 2)))
    (by fun_prop) ?_ (hr.congr (fun t => ?_) rfl rfl rfl)
  · simp only [X0, ei, ej, ek]
    exact mul_ne_zero (by rw [← two_mul]; exact mul_ne_zero two_ne_zero h0) (mul_ne_zero h1 h2)
  · rw [hp t (X t ^ 2)]; ring

/-- Expansion of the three signed singular values. -/
theorem lam_jet {l : E3} (h0 : 0 < l 0) (h01 : l 0 < l 1) (h12 : l 1 < l 2) (a b : E3) :
    J2 (fun t => lam (diagonal l + t • vecMulVec a b) 0) (l 0) (a 0 * b 0)
      (mm (l 0) (l 1) (l 2) (a 0 * b 0) (a 1 * b 1) (a 2 * b 2) (uu a b 0 1) (uu a b 0 2)) ∧
    J2 (fun t => lam (diagonal l + t • vecMulVec a b) 1) (l 1) (a 1 * b 1)
      (mm (l 1) (l 0) (l 2) (a 1 * b 1) (a 0 * b 0) (a 2 * b 2) (uu a b 0 1) (uu a b 1 2)) ∧
    J2 (fun t => lam (diagonal l + t • vecMulVec a b) 2) (l 2) (a 2 * b 2)
      (mm (l 2) (l 0) (l 1) (a 2 * b 2) (a 0 * b 0) (a 1 * b 1) (uu a b 0 2) (uu a b 1 2)) := by
  have hl : Ord l := ⟨by linarith, h01.le, h12.le⟩
  have hc : Continuous fun t : ℝ => diagonal l + t • vecMulVec a b :=
    continuous_const.add (continuous_id.smul continuous_const)
  have cm := fun i => ((continuous_lam i).comp hc).continuousAt (x := (0 : ℝ))
  have e0 : ∀ i, lam (diagonal l + (0 : ℝ) • vecMulVec a b) i = l i := fun i => by
    rw [zero_smul, add_zero, lam_diagonal hl]
  have j1 := (J2.poly _ _ _).congr (fun t => (frob_line l a b t).symm) rfl rfl rfl
  have j2 := (J2.poly _ _ _).congr (fun t => (min2_line l a b t).symm) rfl rfl rfl
  have j3 := (J2.poly _ _ _).congr (fun t => (det_line l a b t).symm) rfl rfl rfl
  have hp := fun t : ℝ => lam_chi (diagonal l + t • vecMulVec a b)
  have d01 : l 0 ^ 2 - l 1 ^ 2 < 0 := by nlinarith
  have d02 : l 0 ^ 2 - l 2 ^ 2 < 0 := by nlinarith
  have d12 : l 1 ^ 2 - l 2 ^ 2 < 0 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · exact lam_jet_aux _ _ _ _ _ (uu a b 1 2) h0.ne' d01.ne d02.ne j1 j2 j3 (cm 0) (cm 1) (cm 2)
      (e0 0) (e0 1) (e0 2) hp
  · refine lam_jet_aux _ _ _ _ _ (uu a b 0 2) (by linarith) (by linarith) d12.ne
      (j1.congr (fun _ => rfl) (by ring) (by ring) (by ring))
      (j2.congr (fun _ => rfl) (by ring) (by ring) (by ring))
      (j3.congr (fun _ => rfl) (by ring) (by ring) (by ring)) (cm 1) (cm 0) (cm 2)
      (e0 1) (e0 0) (e0 2) fun t y => (hp t y).trans (by simp only [Function.comp_apply]; ring)
  · refine lam_jet_aux _ _ _ _ _ (uu a b 0 1) (by linarith) (by linarith) (by linarith)
      (j1.congr (fun _ => rfl) (by ring) (by ring) (by ring))
      (j2.congr (fun _ => rfl) (by ring) (by ring) (by ring))
      (j3.congr (fun _ => rfl) (by ring) (by ring) (by ring)) (cm 2) (cm 0) (cm 1)
      (e0 2) (e0 0) (e0 1) fun t y => (hp t y).trans (by simp only [Function.comp_apply]; ring)

end Morrey
