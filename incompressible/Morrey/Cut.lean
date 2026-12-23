import Mathlib
import Morrey.Shear

/-! # Volume-preserving cut-off of a shear

`T x = x + (c·∇S) e`, `U x = x + (e·∇S) c`, `Φ = U ∘ T⁻¹`, with `S = θ(x) h(b·x)`. -/

open Matrix Filter Topology Set

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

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

/-- Gradient determinant of `x ↦ x + p(x) a`. -/
lemma det_grad_add_smul {p : E3 → ℝ} {p' : E3 →L[ℝ] ℝ} {x : E3} (a : E3)
    (h : HasFDerivAt p p' x) :
    det (grad (fun y => y + p y • a) x) = 1 + p' a := by
  have hg : grad (fun y => y + p y • a) x
      = 1 + (1 : ℝ) • vecMulVec a (fun j => p' (Pi.single j 1)) := by
    have hd := ((hasFDerivAt_id x).add (h.smul_const a)).fderiv
    ext i j
    have : fderiv ℝ (fun y => y + p y • a) x = _ := hd
    simp only [grad, this]
    simp [vecMulVec_apply, Matrix.one_apply, Pi.single_apply, mul_comm]
  have hp : p' a = ∑ j, a j * p' (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' a]
    simp
  rw [hg, det_rankOne, hp]
  simp [dotProduct, mul_comm]

section
variable {c e : E3} {L : E3 →L[ℝ] ℝ} {θ : E3 → ℝ} {s κ : ℝ}

noncomputable def h0 (s κ η : ℝ) : ℝ := -(s / κ ^ 2) * Real.cos (κ * η)
noncomputable def h1 (s κ η : ℝ) : ℝ := s / κ * Real.sin (κ * η)
noncomputable def h2 (s κ η : ℝ) : ℝ := s * Real.cos (κ * η)

lemma hasDerivAt_h0 (hκ : κ ≠ 0) (η : ℝ) : HasDerivAt (h0 s κ) (h1 s κ η) η := by
  have := (((hasDerivAt_id η).const_mul κ).cos).const_mul (-(s / κ ^ 2))
  refine this.congr_deriv ?_
  simp only [h1, id]; field_simp

lemma hasDerivAt_h1 (hκ : κ ≠ 0) (η : ℝ) : HasDerivAt (h1 s κ) (h2 s κ η) η := by
  have := (((hasDerivAt_id η).const_mul κ).sin).const_mul (s / κ)
  refine this.congr_deriv ?_
  simp only [h2, id]; field_simp

/-- `v·∇θ`. -/
noncomputable def dir (θ : E3 → ℝ) (v x : E3) : ℝ := fderiv ℝ θ x v

noncomputable def pc (θ : E3 → ℝ) (L : E3 →L[ℝ] ℝ) (c : E3) (s κ : ℝ) (x : E3) : ℝ :=
  dir θ c x * h0 s κ (L x)
noncomputable def ge (θ : E3 → ℝ) (L : E3 →L[ℝ] ℝ) (e : E3) (s κ : ℝ) (x : E3) : ℝ :=
  dir θ e x * h0 s κ (L x) + θ x * h1 s κ (L x)

lemma contDiff_dir (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (v : E3) : ContDiff ℝ (⊤ : ℕ∞) (dir θ v) :=
  (hθ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma contDiff_h (s κ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (h0 s κ) ∧ ContDiff ℝ (⊤ : ℕ∞) (h1 s κ) := by
  constructor
  · unfold h0; fun_prop
  · unfold h1; fun_prop

lemma contDiff_pc (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) : ContDiff ℝ (⊤ : ℕ∞) (pc θ L c s κ) :=
  (contDiff_dir hθ c).mul ((contDiff_h s κ).1.comp L.contDiff)

lemma contDiff_ge (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) : ContDiff ℝ (⊤ : ℕ∞) (ge θ L e s κ) :=
  ((contDiff_dir hθ e).mul ((contDiff_h s κ).1.comp L.contDiff)).add
    (hθ.mul ((contDiff_h s κ).2.comp L.contDiff))

lemma hasFDerivAt_pc (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hκ : κ ≠ 0) (x : E3) :
    HasFDerivAt (pc θ L c s κ) (dir θ c x • (h1 s κ (L x) • L)
      + h0 s κ (L x) • fderiv ℝ (dir θ c) x) x := by
  have hd := ((contDiff_dir hθ c).differentiable (by simp) x).hasFDerivAt
  exact hd.mul ((hasDerivAt_h0 hκ (L x)).comp_hasFDerivAt x L.hasFDerivAt)

lemma hasFDerivAt_ge (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hκ : κ ≠ 0) (x : E3) :
    HasFDerivAt (ge θ L e s κ) ((dir θ e x • (h1 s κ (L x) • L)
      + h0 s κ (L x) • fderiv ℝ (dir θ e) x)
      + (θ x • (h2 s κ (L x) • L) + h1 s κ (L x) • fderiv ℝ θ x)) x := by
  have hd := ((contDiff_dir hθ e).differentiable (by simp) x).hasFDerivAt
  have hθ' := (hθ.differentiable (by simp) x).hasFDerivAt
  exact (hd.mul ((hasDerivAt_h0 hκ (L x)).comp_hasFDerivAt x L.hasFDerivAt)).add
    (hθ'.mul ((hasDerivAt_h1 hκ (L x)).comp_hasFDerivAt x L.hasFDerivAt))

lemma dir_symm (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (x : E3) :
    fderiv ℝ (dir θ c) x e = fderiv ℝ (dir θ e) x c := by
  have hd : DifferentiableAt ℝ (fderiv ℝ θ) x :=
    (hθ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have h : ∀ v w : E3, fderiv ℝ (dir θ v) x w = fderiv ℝ (fderiv ℝ θ) x w v := fun v w => by
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv
    have e' : fderiv ℝ (dir θ v) x = _ := this
    rw [e']; simp
  rw [h, h]
  exact (hθ.contDiffAt.isSymmSndFDerivAt (by simp)) e c

/-- Both maps have the same Jacobian determinant. -/
lemma jac_eq (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hκ : κ ≠ 0) (hc : L c = 0) (he : L e = 1) (x : E3) :
    fderiv ℝ (pc θ L c s κ) x e = fderiv ℝ (ge θ L e s κ) x c := by
  rw [(hasFDerivAt_pc hθ hκ x).fderiv, (hasFDerivAt_ge hθ hκ x).fderiv]
  simp [hc, he, dir_symm hθ x (c := c) (e := e), dir]
  ring

lemma h_bounds (hκ : 1 ≤ κ) (η : ℝ) :
    |h0 s κ η| ≤ |s| / κ ∧ |h1 s κ η| ≤ |s| / κ ∧ |h2 s κ η| ≤ |s| := by
  have h0' : 0 < κ := by linarith
  have a : |s| / κ ^ 2 ≤ |s| / κ :=
    div_le_div_of_nonneg_left (abs_nonneg s) h0' (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, abs_mul, abs_neg, abs_div, abs_of_pos (pow_pos h0' 2)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans a
  · rw [h1, abs_mul, abs_div, abs_of_pos h0']
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  · rw [h2, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg s) (Real.abs_cos_le_one _)

/-- Uniform bounds for `pc`, `ge` and their derivatives. -/
lemma cut_bounds (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hsupp : HasCompactSupport θ)
    (h01 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (L : E3 →L[ℝ] ℝ) (c e : E3) (s : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ κ, 1 ≤ κ → ∀ x,
      |pc θ L c s κ x| ≤ K / κ ∧ |ge θ L e s κ x| ≤ K / κ ∧
      ‖fderiv ℝ (pc θ L c s κ) x‖ ≤ K / κ ∧ ‖fderiv ℝ (ge θ L e s κ) x‖ ≤ K / κ + |s| * ‖L‖ := by
  have sd : ∀ v, HasCompactSupport (dir θ v) := fun v =>
    (hsupp.fderiv ℝ).comp_left (g := fun A : E3 →L[ℝ] ℝ => A v) (by simp)
  have bdir : ∀ v, ∃ C, ∀ x, ‖dir θ v x‖ ≤ C := fun v =>
    (sd v).exists_bound_of_continuous (contDiff_dir hθ v).continuous
  have bd2 : ∀ v, ∃ C, ∀ x, ‖fderiv ℝ (dir θ v) x‖ ≤ C := fun v =>
    ((sd v).fderiv ℝ).exists_bound_of_continuous
      ((contDiff_dir hθ v).continuous_fderiv (by simp))
  obtain ⟨C1, H1⟩ := bdir c
  obtain ⟨C2, H2⟩ := bdir e
  obtain ⟨C3, H3⟩ := bd2 c
  obtain ⟨C4, H4⟩ := bd2 e
  obtain ⟨C5, H5⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous
    (hθ.continuous_fderiv (by simp))
  have p1 := (norm_nonneg _).trans (H1 0)
  have p2 := (norm_nonneg _).trans (H2 0)
  have p3 := (norm_nonneg _).trans (H3 0)
  have p4 := (norm_nonneg _).trans (H4 0)
  have p5 := (norm_nonneg _).trans (H5 0)
  have pL := norm_nonneg L
  have ps := abs_nonneg s
  let K0 := C1 + C2 + C3 + C4 + C5 + 1 + C1 * ‖L‖ + C2 * ‖L‖
  refine ⟨K0 * |s|, by positivity, ?_⟩
  intro κ hκ x
  obtain ⟨b0, b1, b2⟩ := h_bounds (s := s) hκ (L x)
  have hκ0 : κ ≠ 0 := by linarith
  have hτ : 0 ≤ |s| / κ := by positivity
  rw [mul_div_assoc]
  set τ := |s| / κ
  have n1 : 0 ≤ C1 * ‖L‖ := by positivity
  have n2 : 0 ≤ C2 * ‖L‖ := by positivity
  have mono : ∀ A, A ≤ K0 → A * τ ≤ K0 * τ := fun A h => mul_le_mul_of_nonneg_right h hτ
  have hθx : |θ x| ≤ 1 := by rw [abs_of_nonneg (h01 x).1]; exact (h01 x).2
  have e1 : |dir θ c x| ≤ C1 := H1 x
  have e2 : |dir θ e x| ≤ C2 := H2 x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pc, abs_mul]
    exact (mul_le_mul e1 b0 (abs_nonneg _) p1).trans (mono _ (by simp only [K0]; linarith))
  · have t1 : |dir θ e x * h0 s κ (L x)| ≤ C2 * τ := by
      rw [abs_mul]; exact mul_le_mul e2 b0 (abs_nonneg _) p2
    have t2 : |θ x * h1 s κ (L x)| ≤ 1 * τ := by
      rw [abs_mul]; exact mul_le_mul hθx b1 (abs_nonneg _) zero_le_one
    refine ((abs_add_le _ _).trans (add_le_add t1 t2)).trans ?_
    rw [← add_mul]; exact mono _ (by simp only [K0]; linarith)
  · rw [(hasFDerivAt_pc hθ hκ0 x).fderiv]
    have t1 : ‖dir θ c x • (h1 s κ (L x) • L)‖ ≤ C1 * (τ * ‖L‖) := by
      rw [norm_smul, norm_smul]
      exact mul_le_mul e1 (mul_le_mul_of_nonneg_right b1 pL) (by positivity) p1
    have t2 : ‖h0 s κ (L x) • fderiv ℝ (dir θ c) x‖ ≤ τ * C3 := by
      rw [norm_smul]; exact mul_le_mul b0 (H3 x) (norm_nonneg _) hτ
    refine ((norm_add_le _ _).trans (add_le_add t1 t2)).trans ?_
    rw [show C1 * (τ * ‖L‖) + τ * C3 = (C1 * ‖L‖ + C3) * τ by ring]
    exact mono _ (by simp only [K0]; linarith)
  · rw [(hasFDerivAt_ge hθ hκ0 x).fderiv]
    have t1 : ‖dir θ e x • (h1 s κ (L x) • L)‖ ≤ C2 * (τ * ‖L‖) := by
      rw [norm_smul, norm_smul]
      exact mul_le_mul e2 (mul_le_mul_of_nonneg_right b1 pL) (by positivity) p2
    have t2 : ‖h0 s κ (L x) • fderiv ℝ (dir θ e) x‖ ≤ τ * C4 := by
      rw [norm_smul]; exact mul_le_mul b0 (H4 x) (norm_nonneg _) hτ
    have t3 : ‖θ x • (h2 s κ (L x) • L)‖ ≤ 1 * (|s| * ‖L‖) := by
      rw [norm_smul, norm_smul]
      exact mul_le_mul hθx (mul_le_mul_of_nonneg_right b2 pL) (by positivity) zero_le_one
    have t4 : ‖h1 s κ (L x) • fderiv ℝ θ x‖ ≤ τ * C5 := by
      rw [norm_smul]; exact mul_le_mul b1 (H5 x) (norm_nonneg _) hτ
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2))
      ((norm_add_le _ _).trans (add_le_add t3 t4)))).trans ?_
    have := mono (C2 * ‖L‖ + C4 + C5) (by simp only [K0]; linarith)
    linarith

lemma norm_sub_le_of_fderiv {g : E3 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {C : ℝ}
    (h : ∀ x, ‖fderiv ℝ g x‖ ≤ C) (x y : E3) : |g x - g y| ≤ C * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg.differentiable (by simp) z) (fun z _ => h z) (mem_univ y) (mem_univ x)

/-- The cut-off shear. -/
theorem exists_cutShear (L : E3 →L[ℝ] ℝ) (c e : E3) (s : ℝ) (hc : L c = 0) (he : L e = 1) :
    ∃ C, 0 ≤ C ∧ ∀ θ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) → ∀ ρ > 0, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∃ Φ : E3 → E3,
        ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (∀ x, det (grad Φ x) = 1) ∧
        (∀ x y, ‖Φ x - Φ y‖ ≤ C * ‖x - y‖) ∧ (∀ x, ‖Φ x - x‖ ≤ ρ) ∧
        (∀ x, θ =ᶠ[𝓝 x] (fun _ => 1) → Φ =ᶠ[𝓝 x] fun y => y + h1 s κ (L y) • c) ∧
        (∀ x, x ∉ tsupport θ → Φ x = x) := by
  refine ⟨2 * (2 + |s| * ‖L‖ * ‖c‖), by positivity, ?_⟩
  intro θ hθ hsupp h01 ρ hρ
  obtain ⟨K, hK, hb⟩ := cut_bounds hθ hsupp h01 L c e s
  let m := min ρ (1 / 4)
  have hm : 0 < m := by positivity
  let A := K * (1 + ‖c‖ + ‖e‖)
  have hA : 0 ≤ A := by positivity
  refine ⟨max 1 (A / m), fun κ hκ => ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκp : 0 < κ := by linarith
  have hκ0 : κ ≠ 0 := hκp.ne'
  have hsmall : K / κ * (1 + ‖c‖ + ‖e‖) ≤ m := by
    have : A / m ≤ κ := (le_max_right _ _).trans hκ
    rw [div_le_iff₀ hm] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hκp]
    linarith
  have hq : 0 ≤ K / κ := by positivity
  have nc := norm_nonneg c
  have ne' := norm_nonneg e
  have qc : 0 ≤ K / κ * ‖c‖ := by positivity
  have qe : 0 ≤ K / κ * ‖e‖ := by positivity
  have hsum : K / κ * ‖c‖ + K / κ * ‖e‖ ≤ m := by nlinarith
  have m4 : m ≤ 1 / 4 := min_le_right _ _
  have mρ : m ≤ ρ := min_le_left _ _
  have hb' := hb κ hκ1
  set p := pc θ L c s κ with hp
  set g := ge θ L e s κ with hg
  have cp : ContDiff ℝ (⊤ : ℕ∞) p := contDiff_pc hθ
  have cg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_ge hθ
  let T : E3 → E3 := fun x => x + p x • e
  let U : E3 → E3 := fun x => x + g x • c
  have cT : ContDiff ℝ (⊤ : ℕ∞) T := contDiff_id.add (cp.smul contDiff_const)
  have cU : ContDiff ℝ (⊤ : ℕ∞) U := contDiff_id.add (cg.smul contDiff_const)
  have lipT : ∀ x y, ‖T x - T y - (x - y)‖ ≤ 1 / 4 * ‖x - y‖ := by
    intro x y
    have h := norm_sub_le_of_fderiv cp (fun x => (hb' x).2.2.1) x y
    have e1 : T x - T y - (x - y) = (p x - p y) • e := by simp only [T, sub_smul]; abel
    rw [e1, norm_smul, Real.norm_eq_abs]
    calc |p x - p y| * ‖e‖ ≤ K / κ * ‖x - y‖ * ‖e‖ := mul_le_mul_of_nonneg_right h ne'
      _ = K / κ * ‖e‖ * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have lipU : ∀ x y, ‖U x - U y‖ ≤ (2 + |s| * ‖L‖ * ‖c‖) * ‖x - y‖ := by
    intro x y
    have h := norm_sub_le_of_fderiv cg (fun x => (hb' x).2.2.2) x y
    have e1 : U x - U y = (x - y) + (g x - g y) • c := by simp only [U, sub_smul]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h' := mul_le_mul_of_nonneg_right h nc
    have := mul_le_mul_of_nonneg_right (show K / κ * ‖c‖ ≤ 1 by linarith) (norm_nonneg (x - y))
    nlinarith
  have hap : ApproximatesLinearOn T
      ((ContinuousLinearEquiv.refl ℝ E3 : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3) univ (1 / 4 : NNReal) := by
    intro x _ y _
    have := lipT x y
    simpa using this
  have hN : Subsingleton E3 ∨ (1 / 4 : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ E3).symm : E3 →L[ℝ] E3)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ E3).symm : E3 →L[ℝ] E3)‖₊ = 1 := by
      have h : ((ContinuousLinearEquiv.refl ℝ E3).symm : E3 →L[ℝ] E3)
        = ContinuousLinearMap.id ℝ E3 := rfl
      rw [h]; exact ContinuousLinearMap.nnnorm_id
    rw [this, inv_one]
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  let H : E3 ≃ₜ E3 := hap.toHomeomorph T hN
  have HT : ∀ x, H x = T x := fun x => rfl
  have TH : ∀ x, T (H.symm x) = x := fun x => H.apply_symm_apply x
  have HsT : ∀ x, H.symm (T x) = x := fun x => H.symm_apply_apply x
  -- Jacobian
  have dT : ∀ x, det (grad T x) = 1 + fderiv ℝ p x e := fun x =>
    det_grad_add_smul e (cp.differentiable (by simp) x).hasFDerivAt
  have dU : ∀ x, det (grad U x) = 1 + fderiv ℝ p x e := fun x => by
    rw [show fderiv ℝ p x e = fderiv ℝ g x c from jac_eq hθ hκ0 hc he x]
    exact det_grad_add_smul c (cg.differentiable (by simp) x).hasFDerivAt
  have dne : ∀ x, 1 + fderiv ℝ p x e ≠ 0 := fun x => by
    have h1 : |fderiv ℝ p x e| ≤ K / κ * ‖e‖ :=
      ((fderiv ℝ p x).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hb' x).2.2.1 ne')
    have := (abs_le.1 h1).1
    intro h; linarith
  have cHs : ContDiff ℝ (⊤ : ℕ∞) H.symm := by
    have hdet : ∀ a, (fderiv ℝ T a).det ≠ 0 := fun a => by
      have : (fderiv ℝ T a).det = det (grad T a) := by
        rw [← lin_grad]
        change LinearMap.det (Matrix.mulVecLin (grad T a)) = _
        rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
      rw [this, dT]; exact dne a
    refine H.contDiff_symm
      (f₀' := fun a => (fderiv ℝ T a).toContinuousLinearEquivOfDetNeZero (hdet a)) ?_ cT
    intro a
    have : (((fderiv ℝ T a).toContinuousLinearEquivOfDetNeZero (hdet a) : E3 ≃L[ℝ] E3) :
        E3 →L[ℝ] E3) = fderiv ℝ T a := by ext; simp
    rw [this]
    exact (cT.differentiable (by simp) a).hasFDerivAt
  have cΦ : ContDiff ℝ (⊤ : ℕ∞) (U ∘ H.symm) := cU.comp cHs
  refine ⟨U ∘ H.symm, cΦ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hcomp : (U ∘ H.symm) ∘ T = U := by funext y; simp [HsT]
    have h := grad_comp (f := U ∘ H.symm) (g := T) (x := H.symm x)
      (cΦ.differentiable (by simp) _) (cT.differentiable (by simp) _)
    rw [hcomp, TH] at h
    have h2 := congrArg det h
    rw [det_mul, dT, dU] at h2
    exact mul_right_cancel₀ (dne (H.symm x)) (by rw [one_mul]; exact h2.symm)
  · intro x y
    have h1 := lipU (H.symm x) (H.symm y)
    have h2 := lipT (H.symm x) (H.symm y)
    rw [TH, TH] at h2
    have h3 : ‖H.symm x - H.symm y‖ ≤ 2 * ‖x - y‖ := by
      have h4 := norm_sub_le (x - y) (x - y - (H.symm x - H.symm y))
      rw [sub_sub_cancel] at h4
      linarith [norm_nonneg (H.symm x - H.symm y), norm_nonneg (x - y)]
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring))
  · intro x
    have e1 : (U ∘ H.symm) x - x = g (H.symm x) • c - p (H.symm x) • e := by
      conv_lhs => rw [← TH x]
      simp only [Function.comp_apply, HsT, U, T]; abel
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have a1 := mul_le_mul_of_nonneg_right (hb' (H.symm x)).2.1 nc
    have a2 := mul_le_mul_of_nonneg_right (hb' (H.symm x)).1 ne'
    simp only [Real.norm_eq_abs]
    linarith
  · intro x hx
    filter_upwards [eventually_eventually_nhds.2 hx] with y hy'
    have hy : θ =ᶠ[𝓝 y] fun _ => 1 := hy'
    have hd : fderiv ℝ θ y = 0 := by rw [hy.fderiv_eq]; simp
    have hy1 : θ y = 1 := hy.self_of_nhds
    have pz : p y = 0 := by simp [hp, pc, dir, hd]
    have gz : g y = h1 s κ (L y) := by simp [hg, ge, dir, hd, hy1]
    have Ty : T y = y := by simp [T, pz]
    have : H.symm y = y := by conv_lhs => rw [← Ty]; exact HsT y
    simp [this, U, gz]
  · intro x hx
    have hz : θ =ᶠ[𝓝 x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.1 hx
    have hd : fderiv ℝ θ x = 0 := by rw [hz.fderiv_eq]; simp
    have hx0 : θ x = 0 := hz.self_of_nhds
    have pz : p x = 0 := by simp [hp, pc, dir, hd]
    have gz : g x = 0 := by simp [hg, ge, dir, hd, hx0]
    have Ty : T x = x := by simp [T, pz]
    have : H.symm x = x := by conv_lhs => rw [← Ty]; exact HsT x
    simp [this, U, gz]
end
end Morrey
