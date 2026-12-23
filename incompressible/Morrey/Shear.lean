import Mathlib
import Morrey.Cube
import Morrey.RankOne

/-! # Composition of three volume-preserving shears -/

open Matrix

namespace Morrey

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- The linear map of a matrix, as a continuous linear map. -/
noncomputable def lin (A : M3) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)

@[simp] lemma lin_apply (A : M3) (x : Fin 3 → ℝ) : lin A x = A *ᵥ x := rfl

lemma lin_comp (A B : M3) : (lin A).comp (lin B) = lin (A * B) := by
  ext x i; simp [mulVec_mulVec]

/-- The gradient matrix of a map. -/
noncomputable def grad (φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : M3 :=
  fun i j => fderiv ℝ φ x (Pi.single j 1) i

lemma grad_of_hasFDerivAt {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {A : M3} {x : Fin 3 → ℝ}
    (h : HasFDerivAt φ (lin A) x) : grad φ x = A := by
  ext i j; simp [grad, h.fderiv]

/-- The shear `x ↦ x + (s/4π) sin(4π b·x) c`. -/
noncomputable def shear (c b : Fin 3 → ℝ) (s : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x + (s / (4 * Real.pi) * Real.sin (4 * Real.pi * (b ⬝ᵥ x))) • c

lemma hasFDerivAt_shear (c b : Fin 3 → ℝ) (s : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (shear c b s)
      (lin (1 + (s * Real.cos (4 * Real.pi * (b ⬝ᵥ x))) • vecMulVec c b)) x := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ b)
  have hL : HasFDerivAt (fun x : Fin 3 → ℝ => b ⬝ᵥ x) L x := L.hasFDerivAt
  have h := (hasFDerivAt_id x).add
    ((((hL.const_mul (4 * Real.pi)).sin).const_mul (s / (4 * Real.pi))).smul_const c)
  refine h.congr_fderiv ?_
  ext y i
  have hp := Real.pi_ne_zero
  have e : (vecMulVec c b *ᵥ y) i = (b ⬝ᵥ y) * c i := by
    simp [mulVec, dotProduct, vecMulVec_apply, Fin.sum_univ_three]; ring
  have hLy : L y = b ⬝ᵥ y := rfl
  simp [add_mulVec, smul_mulVec, e, hLy]
  field_simp

lemma contDiff_shear (c b : Fin 3 → ℝ) (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shear c b s) := by
  have : ContDiff ℝ (⊤ : ℕ∞) fun x : Fin 3 → ℝ => b ⬝ᵥ x := by
    unfold dotProduct; fun_prop
  unfold shear
  exact contDiff_id.add ((contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul this))).smul contDiff_const)

/-- A shear with `4π b·k ∈ 2πℤ` commutes with integer translations. -/
lemma shear_add_int {c b : Fin 3 → ℝ} (s : ℝ) (x : Fin 3 → ℝ) (k : Fin 3 → ℤ) (n : ℤ)
    (h : 2 * (b ⬝ᵥ fun i => (k i : ℝ)) = n) :
    shear c b s (x + fun i => (k i : ℝ)) = shear c b s x + fun i => (k i : ℝ) := by
  have : 4 * Real.pi * (b ⬝ᵥ (x + fun i => (k i : ℝ)))
      = 4 * Real.pi * (b ⬝ᵥ x) + n * (2 * Real.pi) := by
    rw [dotProduct_add, ← h]; ring
  rw [shear, shear, this, Real.sin_add_int_mul_two_pi]
  abel

noncomputable def c1 : Fin 3 → ℝ := ![2, -1, 0]
noncomputable def b1 : Fin 3 → ℝ := ![1 / 2, 1, 0]
noncomputable def c2 : Fin 3 → ℝ := ![0, 1, -(1 / 2)]
noncomputable def b2 : Fin 3 → ℝ := ![0, 1, 2]
noncomputable def c4 : Fin 3 → ℝ := ![-304, 0, -76]
noncomputable def b4 : Fin 3 → ℝ := ![1 / 2, 0, -2]

/-- The base point `diag(1/4, 1, 4)`. -/
noncomputable def F0 : M3 := diagonal ![1 / 4, 1, 4]

/-- The gradient as a function of the three shear amplitudes. -/
noncomputable def gradU (f₁ f₄ f₂ : ℝ) : M3 :=
  F0 * ((1 + f₁ • vecMulVec c1 b1) * ((1 + f₄ • vecMulVec c4 b4) * (1 + f₂ • vecMulVec c2 b2)))

/-- The three shear amplitudes as functions of `ε` and the phases. -/
noncomputable def a1 (ε : ℝ) (w : ℝ × ℝ) : ℝ :=
  ε * Real.cos (w.1 - 152 * ε ^ 2 * Real.sin (w.1 - w.2))
noncomputable def a4 (ε : ℝ) (w : ℝ × ℝ) : ℝ := ε ^ 2 * Real.cos (w.1 - w.2)
noncomputable def a2 (ε : ℝ) (w : ℝ × ℝ) : ℝ := ε * Real.cos w.2

/-- The composed shears. -/
noncomputable def S (ε : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  shear c1 b1 ε (shear c4 b4 (ε ^ 2) (shear c2 b2 ε x))

/-- The periodic perturbation. -/
noncomputable def φ (ε : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := F0 *ᵥ (S ε x) - F0 *ᵥ x

lemma phase2 (x : Fin 3 → ℝ) : 4 * Real.pi * (b2 ⬝ᵥ x) = pY x := by
  simp [b2, pY, dotProduct, Fin.sum_univ_three]

lemma dot_shear (b c b' : Fin 3 → ℝ) (s : ℝ) (x : Fin 3 → ℝ) :
    4 * Real.pi * (b ⬝ᵥ shear c b' s x) = 4 * Real.pi * (b ⬝ᵥ x)
      + s * Real.sin (4 * Real.pi * (b' ⬝ᵥ x)) * (b ⬝ᵥ c) := by
  have hp := Real.pi_ne_zero
  rw [shear, dotProduct_add, dotProduct_smul, smul_eq_mul]
  field_simp

lemma phase4 (ε : ℝ) (x : Fin 3 → ℝ) :
    4 * Real.pi * (b4 ⬝ᵥ shear c2 b2 ε x) = pX ε x - pY x := by
  rw [dot_shear, phase2]
  simp [b4, c2, pX, pY, dotProduct, Fin.sum_univ_three]; ring

lemma phase1 (ε : ℝ) (x : Fin 3 → ℝ) :
    4 * Real.pi * (b1 ⬝ᵥ shear c4 b4 (ε ^ 2) (shear c2 b2 ε x))
      = pX ε x - 152 * ε ^ 2 * Real.sin (pX ε x - pY x) := by
  rw [dot_shear, phase4, dot_shear, phase2]
  simp [b1, c2, c4, pX, pY, dotProduct, Fin.sum_univ_three]; ring

lemma hasFDerivAt_comp3 {c b c' b' c'' b'' x : Fin 3 → ℝ} {s s' s'' p p' p'' : ℝ}
    (h2 : 4 * Real.pi * (b'' ⬝ᵥ x) = p'')
    (h4 : 4 * Real.pi * (b' ⬝ᵥ shear c'' b'' s'' x) = p')
    (h1 : 4 * Real.pi * (b ⬝ᵥ shear c' b' s' (shear c'' b'' s'' x)) = p) :
    HasFDerivAt (fun x => shear c b s (shear c' b' s' (shear c'' b'' s'' x)))
      (lin ((1 + (s * Real.cos p) • vecMulVec c b) * ((1 + (s' * Real.cos p') • vecMulVec c' b') *
        (1 + (s'' * Real.cos p'') • vecMulVec c'' b'')))) x := by
  subst h1 h4 h2
  rw [← lin_comp, ← lin_comp]
  exact (hasFDerivAt_shear c b s _).comp x
    ((hasFDerivAt_shear c' b' s' _).comp x (hasFDerivAt_shear c'' b'' s'' x))

theorem hasFDerivAt_S (ε : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (S ε) (lin ((1 + a1 ε (pX ε x, pY x) • vecMulVec c1 b1) *
      ((1 + a4 ε (pX ε x, pY x) • vecMulVec c4 b4) *
        (1 + a2 ε (pX ε x, pY x) • vecMulVec c2 b2)))) x :=
  hasFDerivAt_comp3 (phase2 x) (phase4 ε x) (phase1 ε x)

theorem grad_φ (ε : ℝ) (x : Fin 3 → ℝ) :
    F0 + grad (φ ε) x
      = gradU (a1 ε (pX ε x, pY x)) (a4 ε (pX ε x, pY x)) (a2 ε (pX ε x, pY x)) := by
  have h := (((lin F0).hasFDerivAt.comp x (hasFDerivAt_S ε x)).sub (lin F0).hasFDerivAt)
  rw [lin_comp] at h
  have e : ∀ A B : M3, lin A - lin B = lin (A - B) := fun A B => by
    ext y i; simp [sub_mulVec]
  rw [e] at h
  have : grad (φ ε) x = _ := grad_of_hasFDerivAt h
  rw [this, gradU, add_sub_cancel]

theorem contDiff_φ (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (φ ε) := by
  have hS : ContDiff ℝ (⊤ : ℕ∞) (S ε) :=
    (contDiff_shear c1 b1 ε).comp ((contDiff_shear c4 b4 (ε ^ 2)).comp (contDiff_shear c2 b2 ε))
  exact ((lin F0).contDiff.comp hS).sub (lin F0).contDiff

theorem per_φ (ε : ℝ) : Per (φ ε) := by
  intro x k
  have hS : S ε (x + fun i => (k i : ℝ)) = S ε x + fun i => (k i : ℝ) := by
    unfold S
    rw [shear_add_int ε x k (2 * k 1 + 4 * k 2) (by
        simp [b2, dotProduct, Fin.sum_univ_three]; ring),
      shear_add_int (ε ^ 2) _ k (k 0 - 4 * k 2) (by
        simp [b4, dotProduct, Fin.sum_univ_three]; ring),
      shear_add_int ε _ k (k 0 + 2 * k 1) (by
        simp [b1, dotProduct, Fin.sum_univ_three]; ring)]
  rw [φ, φ, hS, mulVec_add, mulVec_add]; abel

/-- The inverse of the deformation gradient. -/
noncomputable def gradV (f₁ f₄ f₂ : ℝ) : M3 :=
  (1 - f₂ • vecMulVec c2 b2) * ((1 - f₄ • vecMulVec c4 b4) * ((1 - f₁ • vecMulVec c1 b1)
    * diagonal ![4, 1, 1 / 4]))

lemma det_shearM {c b : Fin 3 → ℝ} (h : b ⬝ᵥ c = 0) (f : ℝ) :
    det (1 + f • vecMulVec c b) = 1 := by
  rw [det_rankOne]; simp [h]

lemma det_F0 : det F0 = 1 := by simp [F0, Fin.prod_univ_three]

theorem det_gradU (f₁ f₄ f₂ : ℝ) : det (gradU f₁ f₄ f₂) = 1 := by
  rw [gradU, det_mul, det_mul, det_mul, det_F0, det_shearM, det_shearM, det_shearM]
  · norm_num
  all_goals simp [b1, c1, b2, c2, b4, c4, dotProduct, Fin.sum_univ_three]
  all_goals norm_num

theorem adjugate_gradU (f₁ f₄ f₂ : ℝ) : adjugate (gradU f₁ f₄ f₂) = gradV f₁ f₄ f₂ := by
  have inv : ∀ {c b : Fin 3 → ℝ}, b ⬝ᵥ c = 0 → ∀ f : ℝ,
      (1 + f • vecMulVec c b) * (1 - f • vecMulVec c b) = 1 := by
    intro c b h f
    have : vecMulVec c b * vecMulVec c b = 0 := by
      rw [vecMulVec_mul_vecMulVec, h]; simp
    rw [mul_sub, Matrix.mul_one, add_mul, Matrix.one_mul, smul_mul_smul_comm, this]; simp
  have i1 := inv (c := c1) (b := b1) (by simp [b1, c1, dotProduct, Fin.sum_univ_three]) f₁
  have i2 := inv (c := c2) (b := b2) (by simp [b2, c2, dotProduct, Fin.sum_univ_three]) f₂
  have i4 := inv (c := c4) (b := b4) (by
    simp [b4, c4, dotProduct, Fin.sum_univ_three]; norm_num) f₄
  have i0 : F0 * diagonal ![4, 1, 1 / 4] = 1 := by
    rw [F0, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp
  have h : gradU f₁ f₄ f₂ * gradV f₁ f₄ f₂ = 1 := by
    simp only [gradU, gradV]
    generalize 1 + f₁ • vecMulVec c1 b1 = A at *
    generalize 1 - f₁ • vecMulVec c1 b1 = A' at *
    generalize 1 + f₂ • vecMulVec c2 b2 = B at *
    generalize 1 - f₂ • vecMulVec c2 b2 = B' at *
    generalize 1 + f₄ • vecMulVec c4 b4 = C at *
    generalize 1 - f₄ • vecMulVec c4 b4 = C' at *
    calc F0 * (A * (C * B)) * (B' * (C' * (A' * diagonal ![4, 1, 1 / 4])))
        = F0 * (A * (C * (B * B') * C') * A') * diagonal ![4, 1, 1 / 4] := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [i2, Matrix.mul_one, i4, Matrix.mul_one, i1, Matrix.mul_one, i0]
  have h' := mul_eq_one_comm.1 h
  calc adjugate (gradU f₁ f₄ f₂) = gradV f₁ f₄ f₂ * gradU f₁ f₄ f₂ * adjugate (gradU f₁ f₄ f₂) := by
        rw [h', Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, mul_adjugate, det_gradU, one_smul, Matrix.mul_one]

end Morrey
