import Mathlib

/-! # General lemmas: rank-one lines, gradients, spectral theorem, periodic averages, diffeomorphisms -/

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

/-- (c) The determinant is affine on rank-one lines, with explicit slope. -/
theorem det_rankOne (A : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) (s : ℝ) :
    det (A + s • vecMulVec a b) = det A + s * (b ⬝ᵥ (adjugate A *ᵥ a)) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

/-- Sorted spectral decomposition of `FᵀF`. -/
theorem exists_sorted_spectral (F : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ), Vᵀ * V = 1 ∧ Monotone μ ∧
      Vᵀ * (Fᵀ * F) * V = diagonal μ := by
  have hH : (Fᵀ * F).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self F
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hH.eigenvectorUnitary.2
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hS : Fᵀ * F = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  have hD : Uᵀ * (Fᵀ * F) * U = diagonal hH.eigenvalues := by
    calc Uᵀ * (Fᵀ * F) * U
        = Uᵀ * (U * diagonal hH.eigenvalues * Uᵀ) * U := congrArg (fun X => Uᵀ * X * U) hS
      _ = (Uᵀ * U) * diagonal hH.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp
  let σ := Tuple.sort hH.eigenvalues
  refine ⟨U.submatrix id σ, hH.eigenvalues ∘ σ, ?_, Tuple.monotone_sort _, ?_⟩
  · have : (U.submatrix id σ)ᵀ * U.submatrix id σ = (Uᵀ * U).submatrix σ σ := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, hU]; simp
  · have : (U.submatrix id σ)ᵀ * (Fᵀ * F) * U.submatrix id σ
        = (Uᵀ * (Fᵀ * F) * U).submatrix σ σ := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, hD]
    ext i j
    simp [diagonal_apply]

section
open MeasureTheory Set Pointwise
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

end

section
open MeasureTheory Set Filter Topology Metric
local notation "E3" => Fin 3 → ℝ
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

lemma lin_grad (f : E3 → E3) (x : E3) : lin (grad f x) = fderiv ℝ f x := by
  have h : ∀ y : E3, fderiv ℝ f x y = ∑ j, y j • fderiv ℝ f x (Pi.single j 1) := fun y => by
    conv_lhs => rw [pi_eq_sum_univ' y]
    simp
  ext y i
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, lin_apply]
  rw [h]
  simp [mulVec, dotProduct, grad, mul_comm]

lemma lin_injective : Function.Injective lin := fun A B h => by
  have : ∀ v, A *ᵥ v = B *ᵥ v := fun v => by rw [← lin_apply, h, lin_apply]
  exact Matrix.ext_of_mulVec_single fun j => this _

lemma grad_comp {f g : E3 → E3} {x : E3} (hf : DifferentiableAt ℝ f (g x))
    (hg : DifferentiableAt ℝ g x) : grad (f ∘ g) x = grad f (g x) * grad g x := by
  apply lin_injective
  rw [← lin_comp, lin_grad, lin_grad, lin_grad, fderiv_comp x hf hg]

/-- A smooth map that is a `1/2`-Lipschitz perturbation of the identity, with nonvanishing
Jacobian, has a smooth two-sided inverse. -/
theorem diffeo_of_near_id {f : E3 → E3} (cf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : ∀ x y, ‖f x - f y - (x - y)‖ ≤ 1 / 2 * ‖x - y‖) (hd : ∀ x, det (grad f x) ≠ 0) :
    ∃ g : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, g (f x) = x) ∧ ∀ x, f (g x) = x := by
  have hap : ApproximatesLinearOn f
      ((ContinuousLinearEquiv.refl ℝ E3 : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3) univ (1 / 2 : NNReal) := by
    intro x _ y _
    have := h x y
    simpa using this
  have hN : Subsingleton E3 ∨ (1 / 2 : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ E3).symm : E3 →L[ℝ] E3)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ E3).symm : E3 →L[ℝ] E3)‖₊ = 1 := by
      have h : ((ContinuousLinearEquiv.refl ℝ E3).symm : E3 →L[ℝ] E3)
        = ContinuousLinearMap.id ℝ E3 := rfl
      rw [h]; exact ContinuousLinearMap.nnnorm_id
    rw [this, inv_one]
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  let H : E3 ≃ₜ E3 := hap.toHomeomorph f hN
  have hdet : ∀ a, (fderiv ℝ f a).det ≠ 0 := fun a => by
    have : (fderiv ℝ f a).det = det (grad f a) := by
      rw [← lin_grad]
      change LinearMap.det (Matrix.mulVecLin (grad f a)) = _
      rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
    rw [this]; exact hd a
  refine ⟨H.symm, ?_, fun x => H.symm_apply_apply x, fun x => H.apply_symm_apply x⟩
  refine H.contDiff_symm
    (f₀' := fun a => (fderiv ℝ f a).toContinuousLinearEquivOfDetNeZero (hdet a)) ?_ cf
  intro a
  have : (((fderiv ℝ f a).toContinuousLinearEquivOfDetNeZero (hdet a) : E3 ≃L[ℝ] E3) :
      E3 →L[ℝ] E3) = fderiv ℝ f a := by ext; simp
  rw [this]
  exact (cf.differentiable (by simp) a).hasFDerivAt

/-- Continuous functions are bounded above on matrices with bounded entries. -/
lemma exists_bound_entries {f : M3 → ℝ} (hf : Continuous f) (M : ℝ) :
    ∃ B, 1 ≤ B ∧ ∀ A : M3, (∀ i j, |A i j| ≤ M) → f A ≤ B := by
  have hK : IsCompact (Set.pi univ fun _ : Fin 3 => Set.pi univ fun _ : Fin 3 => Icc (-M) M) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun A : Fin 3 → Fin 3 → ℝ => f A) hf.continuousOn
  refine ⟨max B 1, le_max_right _ _, fun A hA => le_max_of_le_left ?_⟩
  exact hB ⟨A, fun i _ j _ => abs_le.1 (hA i j), rfl⟩

end

end Morrey
