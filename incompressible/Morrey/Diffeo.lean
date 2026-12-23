import Mathlib
import Morrey.Boundary

/-! # The competitor can be chosen to be a smooth diffeomorphism

For small amplitude both factors `T` and `U` of the cut-off shear `Φ = U ∘ T⁻¹` are small
Lipschitz perturbations of the identity, hence smooth diffeomorphisms of `ℝ³`. -/

open Matrix MeasureTheory Set Filter Topology Metric

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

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

/-- The cut-off shear is a smooth diffeomorphism when the amplitude is small. -/
theorem exists_cutShear_diffeo (L : E3 →L[ℝ] ℝ) (c e : E3) (s : ℝ) (hc : L c = 0) (he : L e = 1)
    (hs : |s| * ‖L‖ * ‖c‖ ≤ 1 / 4) :
    ∃ C, 0 ≤ C ∧ ∀ θ : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ →
      (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) → ∀ ρ > 0, ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∃ Φ : E3 → E3,
        ContDiff ℝ (⊤ : ℕ∞) Φ ∧ (∀ x, det (grad Φ x) = 1) ∧
        (∀ x y, ‖Φ x - Φ y‖ ≤ C * ‖x - y‖) ∧ (∀ x, ‖Φ x - x‖ ≤ ρ) ∧
        (∀ x, θ =ᶠ[𝓝 x] (fun _ => 1) → Φ =ᶠ[𝓝 x] fun y => y + h1 s κ (L y) • c) ∧
        (∀ x, x ∉ tsupport θ → Φ x = x) ∧
        ∃ Φi : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) Φi ∧ (∀ x, Φi (Φ x) = x) ∧ ∀ x, Φ (Φi x) = x := by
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
  obtain ⟨Ti, cHs, HsT, TH⟩ := diffeo_of_near_id cT
    (fun x y => (lipT x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)))
    (fun x => by rw [dT]; exact dne x)
  have lipU' : ∀ x y, ‖U x - U y - (x - y)‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y
    have h := norm_sub_le_of_fderiv cg (fun x => (hb' x).2.2.2) x y
    have e1 : U x - U y - (x - y) = (g x - g y) • c := by simp only [U, sub_smul]; abel
    rw [e1, norm_smul, Real.norm_eq_abs]
    calc |g x - g y| * ‖c‖ ≤ (K / κ + |s| * ‖L‖) * ‖x - y‖ * ‖c‖ :=
          mul_le_mul_of_nonneg_right h nc
      _ = (K / κ * ‖c‖ + |s| * ‖L‖ * ‖c‖) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨Ui, cUi, UiU, UUi⟩ := diffeo_of_near_id cU lipU' (fun x => by rw [dU]; exact dne x)
  have cΦ : ContDiff ℝ (⊤ : ℕ∞) (U ∘ Ti) := cU.comp cHs
  refine ⟨U ∘ Ti, cΦ, ?_, ?_, ?_, ?_, ?_, T ∘ Ui, cT.comp cUi,
    fun x => by simp only [Function.comp_apply, UiU, TH],
    fun x => by simp only [Function.comp_apply, HsT, UUi]⟩
  · intro x
    have hcomp : (U ∘ Ti) ∘ T = U := by funext y; simp [HsT]
    have h := grad_comp (f := U ∘ Ti) (g := T) (x := Ti x)
      (cΦ.differentiable (by simp) _) (cT.differentiable (by simp) _)
    rw [hcomp, TH] at h
    have h2 := congrArg det h
    rw [det_mul, dT, dU] at h2
    exact mul_right_cancel₀ (dne (Ti x)) (by rw [one_mul]; exact h2.symm)
  · intro x y
    have h1 := lipU (Ti x) (Ti y)
    have h2 := lipT (Ti x) (Ti y)
    rw [TH, TH] at h2
    have h3 : ‖Ti x - Ti y‖ ≤ 2 * ‖x - y‖ := by
      have h4 := norm_sub_le (x - y) (x - y - (Ti x - Ti y))
      rw [sub_sub_cancel] at h4
      linarith [norm_nonneg (Ti x - Ti y), norm_nonneg (x - y)]
    refine h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring))
  · intro x
    have e1 : (U ∘ Ti) x - x = g (Ti x) • c - p (Ti x) • e := by
      conv_lhs => rw [← TH x]
      simp only [Function.comp_apply, HsT, U, T]; abel
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have a1 := mul_le_mul_of_nonneg_right (hb' (Ti x)).2.1 nc
    have a2 := mul_le_mul_of_nonneg_right (hb' (Ti x)).1 ne'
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
    have : Ti y = y := by conv_lhs => rw [← Ty]; exact HsT y
    simp [this, U, gz]
  · intro x hx
    have hz : θ =ᶠ[𝓝 x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.1 hx
    have hd : fderiv ℝ θ x = 0 := by rw [hz.fderiv_eq]; simp
    have hx0 : θ x = 0 := hz.self_of_nhds
    have pz : p x = 0 := by simp [hp, pc, dir, hd]
    have gz : g x = 0 := by simp [hg, ge, dir, hd, hx0]
    have Ty : T x = x := by simp [T, pz]
    have : Ti x = x := by conv_lhs => rw [← Ty]; exact HsT x
    simp [this, U, gz]

/-- For some amplitude `0 < ε ≤ ε₁`, with `ε₁` prescribed, the energy of the periodic map is pointwise at most a constant
`c < 20` plus a continuous function whose average vanishes after every integer rescaling. -/
theorem energy_bound_small {r ε₁ : ℝ} (hr : 0 < r) (hε₁ : 0 < ε₁) :
    ∃ (ε c : ℝ) (T : (Fin 3 → ℝ) → ℝ), 0 < ε ∧ ε ≤ ε₁ ∧ c < 20 ∧
    Continuous T ∧ (∀ x, N r (F0 + grad (φ ε) x) ≤ c + T x) ∧
    ∀ k : ℕ, k ≠ 0 → ∫ x in cube, T ((k : ℝ) • x) = 0 := by
  have ju := jet_uP jet_a1 jet_a4 jet_a2
  have jv := jet_vP jet_a1 jet_a4 jet_a2
  obtain ⟨A, hA, bA⟩ := ju.small
  obtain ⟨B, hB, bB⟩ := jv.small
  obtain ⟨C, hC, bC⟩ := jet_energy.small
  obtain ⟨D, hD, bD⟩ := jet_energy.remainder
  let K := 33 * A + 15 * B + C + D + 1
  have hK : 0 < K := by positivity
  let ε := min (min 1 ε₁) (min (r / 8) 1 / K)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hKε : K * ε ≤ min (r / 8) 1 := by
    have : ε ≤ min (r / 8) 1 / K := min_le_right _ _
    rw [le_div_iff₀ hK] at this; linarith
  have hK1 : K * ε ≤ r / 8 := hKε.trans (min_le_left _ _)
  have hK2 : K * ε ≤ 1 := hKε.trans (min_le_right _ _)
  have hKe : K * ε = 33 * (A * ε) + 15 * (B * ε) + C * ε + D * ε + ε := by simp only [K]; ring
  have nA : 0 ≤ A * ε := by positivity
  have nB : 0 ≤ B * ε := by positivity
  have nC : 0 ≤ C * ε := by positivity
  have nD : 0 ≤ D * ε := by positivity
  have habs : |ε| = ε := abs_of_pos hε
  -- pointwise bound
  have key : ∀ w : ℝ × ℝ, N r (gradU (a1 ε w) (a4 ε w) (a2 ε w)) ≤
      20 + (ε * TP L1 w.1 w.2 + ε ^ 2 * TP L2 w.1 w.2 + ε ^ 3 * TP L3 w.1 w.2
        + ε ^ 4 * (-(1539156199 / 22195200) + TP L4 w.1 w.2)) + D * ε ^ 5 := by
    intro w
    have hu := bA ε w (by rw [habs]; exact hε1)
    have hv := bB ε w (by rw [habs]; exact hε1)
    have hg := bC ε w (by rw [habs]; exact hε1)
    have hd := bD ε w (by rw [habs]; exact hε1)
    rw [habs] at hu hv hg hd
    have mm : frobSq (gradU (a1 ε w) (a4 ε w) (a2 ε w)) = 273 / 16
        + 255 / 16 * uF (gradU (a1 ε w) (a4 ε w) (a2 ε w))
        + 225 / 16 * vF (gradU (a1 ε w) (a4 ε w) (a2 ε w)) := by
      simp only [uF, vF, uu, vv]; ring
    rw [uF_gradU, vF_gradU] at mm
    rw [N, mm, uF_gradU, vF_gradU]
    generalize uP (a1 ε w) (a4 ε w) (a2 ε w) = u at *
    generalize vP (a1 ε w) (a4 ε w) (a2 ε w) = v at *
    have hG : 20 + G u v ≤ 20 + (ε * TP L1 w.1 w.2 + ε ^ 2 * TP L2 w.1 w.2 + ε ^ 3 * TP L3 w.1 w.2
        + ε ^ 4 * (-(1539156199 / 22195200) + TP L4 w.1 w.2)) + D * ε ^ 5 := by
      linarith [(abs_le.1 hd).2]
    refine le_trans ?_ hG
    have g1 := (abs_le.1 hg).1
    have u1 := le_abs_self u
    have v1 := le_abs_self v
    have hP : P r u v ≤ G u v := by simp only [P]; linarith
    have hW : W r u v ≤ G u v := by
      unfold W; split_ifs
      · exact max_le le_rfl hP
      · exact hP
    exact max_le (by linarith) (by linarith)
  have t := fun L => continuous_TP ε L
  refine ⟨ε, 20 - 1539156199 / 22195200 * ε ^ 4 + D * ε ^ 5,
    fun x => (ε * TP L1 (pX ε x) (pY x) + ε ^ 2 * TP L2 (pX ε x) (pY x)
      + ε ^ 3 * TP L3 (pX ε x) (pY x)) + ε ^ 4 * TP L4 (pX ε x) (pY x), hε, hεε₁, ?_, ?_, ?_, ?_⟩
  · have e4 : 0 < ε ^ 4 := by positivity
    have : D * ε ≤ 1 := by linarith
    have h5 : D * ε ^ 5 ≤ ε ^ 4 := by nlinarith
    linarith
  · exact (((continuous_const.mul (t L1)).add (continuous_const.mul (t L2))).add
      (continuous_const.mul (t L3))).add (continuous_const.mul (t L4))
  · intro x
    rw [grad_φ]
    refine (key (pX ε x, pY x)).trans_eq ?_
    ring
  · intro k hk
    have t' := fun L => continuous_TP_scaled ε k L
    have i : ∀ (a : ℝ) L, IntegrableOn
        (fun x : Fin 3 → ℝ => a * TP L (pX ε ((k : ℝ) • x)) (pY ((k : ℝ) • x))) cube :=
      fun a L => (continuous_const.mul (t' L)).integrableOn_Icc
    let f : ℝ → List (ℝ × ℝ × ℤ × ℤ) → (Fin 3 → ℝ) → ℝ := fun a L x =>
      a * TP L (pX ε ((k : ℝ) • x)) (pY ((k : ℝ) • x))
    have i12 : IntegrableOn (fun x => f ε L1 x + f (ε ^ 2) L2 x) cube := (i ε L1).add (i (ε ^ 2) L2)
    have i123 : IntegrableOn (fun x => f ε L1 x + f (ε ^ 2) L2 x + f (ε ^ 3) L3 x) cube :=
      i12.add (i (ε ^ 3) L3)
    change ∫ x in cube, (f ε L1 x + f (ε ^ 2) L2 x + f (ε ^ 3) L3 x + f (ε ^ 4) L4 x) = 0
    rw [integral_add i123 (i (ε ^ 4) L4), integral_add i12 (i (ε ^ 3) L3)]
    rw [integral_add (i ε L1) (i (ε ^ 2) L2), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, avg_TP_scaled ε hk _ L1_ok,
      avg_TP_scaled ε hk _ L2_ok, avg_TP_scaled ε hk _ L3_ok, avg_TP_scaled ε hk _ L4_ok]
    simp

/-- A smooth isochoric diffeomorphism of `ℝ³` equal to `F₀ x` outside a compact subset of the open unit cube,
with strictly smaller energy. -/
theorem boundary_diffeo_energy_lt {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) :
    ∃ u : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) u ∧
      (Function.Bijective u ∧ ∃ w : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) w ∧
        (∀ x, w (u x) = x) ∧ ∀ y, u (w y) = y) ∧
      (∃ K : Set E3, IsCompact K ∧ (∀ x ∈ K, ∀ i, 0 < x i ∧ x i < 1) ∧
        ∀ x, x ∉ K → u x = F0 *ᵥ x) ∧
      (∀ x, det (grad u x) = 1) ∧
      IntegrableOn (fun x => N r (grad u x)) cube ∧
      ∫ x in cube, N r (grad u x) < N r F0 := by
  let R := ‖form b1‖ * ‖c1‖ + ‖form b4‖ * ‖c4‖ + ‖form b2‖ * ‖c2‖
  have hR : 0 ≤ R := by positivity
  obtain ⟨ε, c, T, hε, hεs, hc, cT, hbound, hmean⟩ :=
    energy_bound_small (ε₁ := 1 / (4 * (1 + R))) hr (by positivity)
  have hεR : ε * (4 * (1 + R)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hεs
  have hε1 : ε ≤ 1 := by nlinarith [mul_nonneg hε.le hR]
  have amp : ∀ (b c : E3) (s : ℝ), 0 ≤ s → s ≤ ε → ‖form b‖ * ‖c‖ ≤ R →
      |s| * ‖form b‖ * ‖c‖ ≤ 1 / 4 := by
    intro b c s h0 h1 h2
    rw [abs_of_nonneg h0, mul_assoc]
    have := mul_le_mul h1 h2 (by positivity) hε.le
    linarith
  have n1 : 0 ≤ ‖form b1‖ * ‖c1‖ := by positivity
  have n4 : 0 ≤ ‖form b4‖ * ‖c4‖ := by positivity
  have n2 : 0 ≤ ‖form b2‖ * ‖c2‖ := by positivity
  -- the three cut-off shears; the Lipschitz constants do not depend on the cut-off
  obtain ⟨C₁, hC₁, H₁⟩ := exists_cutShear_diffeo (form b1) c1 ![2, 0, 0] ε
    (by simp [b1, c1, dotProduct, Fin.sum_univ_three])
    (by simp [b1, dotProduct, Fin.sum_univ_three])
    (amp b1 c1 ε hε.le le_rfl (by simp only [R]; linarith))
  obtain ⟨C₄, hC₄, H₄⟩ := exists_cutShear_diffeo (form b4) c4 ![2, 0, 0] (ε ^ 2)
    (by simp [b4, c4, dotProduct, Fin.sum_univ_three]; norm_num)
    (by simp [b4, dotProduct, Fin.sum_univ_three])
    (amp b4 c4 (ε ^ 2) (sq_nonneg ε) (by nlinarith) (by simp only [R]; linarith))
  obtain ⟨C₂, hC₂, H₂⟩ := exists_cutShear_diffeo (form b2) c2 ![0, 1, 0] ε
    (by simp [b2, c2, dotProduct, Fin.sum_univ_three])
    (by simp [b2, dotProduct, Fin.sum_univ_three])
    (amp b2 c2 ε hε.le le_rfl (by simp only [R]; linarith))
  let M := ‖lin F0‖ * (C₁ * (C₄ * C₂))
  have hM : 0 ≤ M := by positivity
  obtain ⟨B, hB, hNB⟩ := exists_bound_entries (continuous_N hr hr') M
  -- width of the boundary layer
  let δ := min (1 / 16) ((20 - c) / (24 * B))
  have h20 : 0 < 20 - c := by linarith
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 16 := min_le_left _ _
  have hδB : B * (12 * δ) ≤ (20 - c) / 2 := by
    have h : δ ≤ (20 - c) / (24 * B) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  let m : E3 := fun _ => 1 / 2
  let θ : ContDiffBump m := ⟨1 / 2 - δ, 1 / 2 - δ / 2, by linarith, by linarith⟩
  have cθ : ContDiff ℝ (⊤ : ℕ∞) θ := θ.contDiff
  have h01 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := fun x => ⟨θ.nonneg, θ.le_one⟩
  have hts : tsupport θ = closedBall m (1 / 2 - δ / 2) := θ.tsupport_eq
  have hone : ∀ x ∈ ball m (1 / 2 - δ), (θ : E3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact θ.one_of_mem_closedBall (ball_subset_closedBall hy)
  obtain ⟨κ₁, K₁⟩ := H₁ θ cθ θ.hasCompactSupport h01 (δ / 2) (by positivity)
  obtain ⟨κ₄, K₄⟩ := H₄ θ cθ θ.hasCompactSupport h01 (δ / 2) (by positivity)
  obtain ⟨κ₂, K₂⟩ := H₂ θ cθ θ.hasCompactSupport h01 (δ / 2) (by positivity)
  -- the frequency
  obtain ⟨n, hn⟩ := exists_nat_ge (max κ₁ (max κ₄ κ₂))
  let k := n + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero n
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hkn : (n : ℝ) ≤ 4 * Real.pi * k := by
    have h1 : (k : ℝ) = n + 1 := by simp [k]
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 := Real.pi_gt_three
    rw [h1]; nlinarith
  obtain ⟨Φ₁, s₁, d₁, l₁, m₁, i₁, o₁, J₁, cJ₁, JΦ₁, ΦJ₁⟩ := K₁ (4 * Real.pi * k)
    ((le_max_left _ _).trans (hn.trans hkn))
  obtain ⟨Φ₄, s₄, d₄, l₄, m₄, i₄, o₄, J₄, cJ₄, JΦ₄, ΦJ₄⟩ := K₄ (4 * Real.pi * k)
    (((le_max_left _ _).trans (le_max_right _ _)).trans (hn.trans hkn))
  obtain ⟨Φ₂, s₂, d₂, l₂, m₂, i₂, o₂, J₂, cJ₂, JΦ₂, ΦJ₂⟩ := K₂ (4 * Real.pi * k)
    (((le_max_right _ _).trans (le_max_right _ _)).trans (hn.trans hkn))
  let Ψ : E3 → E3 := Φ₁ ∘ (Φ₄ ∘ Φ₂)
  let u : E3 → E3 := lin F0 ∘ Ψ
  have cΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ := s₁.comp (s₄.comp s₂)
  have cu : ContDiff ℝ (⊤ : ℕ∞) u := (lin F0).contDiff.comp cΨ
  have df : ∀ {f : E3 → E3}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ x, DifferentiableAt ℝ f x :=
    fun h x => h.differentiable (by simp) x
  have hdet : ∀ x, det (grad u x) = 1 := by
    intro x
    have e0 : grad (lin F0) (Ψ x) = F0 := grad_of_hasFDerivAt (lin F0).hasFDerivAt
    rw [grad_comp (df (lin F0).contDiff _) (df cΨ x), det_mul, e0, det_F0,
      grad_comp (df s₁ _) (df (s₄.comp s₂) x), det_mul, d₁,
      grad_comp (df s₄ _) (df s₂ x), det_mul, d₄, d₂]
    norm_num
  -- uniform gradient bound
  have hlip : ∀ x y, ‖u x - u y‖ ≤ M * ‖x - y‖ := by
    intro x y
    have e : u x - u y = lin F0 (Ψ x - Ψ y) := by simp only [u, Function.comp_apply, map_sub]
    have h3 : ‖Ψ x - Ψ y‖ ≤ C₁ * (C₄ * (C₂ * ‖x - y‖)) :=
      (l₁ _ _).trans (mul_le_mul_of_nonneg_left
        ((l₄ _ _).trans (mul_le_mul_of_nonneg_left (l₂ x y) hC₄)) hC₁)
    rw [e]
    refine ((lin F0).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_eq ?_)
    simp only [M]; ring
  have hentry : ∀ x i j, |grad u x i j| ≤ M := by
    intro x i j
    have h1 : ‖fderiv ℝ u x‖ ≤ M :=
      norm_fderiv_le_of_lip' ℝ hM (Eventually.of_forall fun y => hlip y x)
    have h2 := (fderiv ℝ u x).le_opNorm (Pi.single j 1)
    have h3 : ‖(Pi.single j 1 : E3)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
      rcases eq_or_ne l j with rfl | h
      · rw [Pi.single_eq_same, norm_one]
      · rw [Pi.single_eq_of_ne h, norm_zero]; exact zero_le_one
    replace h2 := h2.trans (mul_le_of_le_one_right (norm_nonneg _) h3)
    exact (norm_le_pi_norm (fderiv ℝ u x (Pi.single j 1)) i).trans (h2.trans h1)
  -- in the interior, the gradient is that of the rescaled periodic map
  have hin : ∀ x ∈ ball m (1 / 2 - 2 * δ), grad u x = F0 + grad (φ ε) ((k : ℝ) • x) := by
    intro x hx
    have x1 : x ∈ ball m (1 / 2 - δ) := ball_subset_ball (by linarith) hx
    have hx' : ‖x - m‖ < 1 / 2 - 2 * δ := by rwa [mem_ball, dist_eq_norm] at hx
    have a2 := m₂ x
    have a4 := m₄ (Φ₂ x)
    have x2 : Φ₂ x ∈ ball m (1 / 2 - δ) := by
      rw [mem_ball, dist_eq_norm]
      have := norm_add_le (Φ₂ x - x) (x - m)
      rw [sub_add_sub_cancel] at this
      linarith
    have x4 : Φ₄ (Φ₂ x) ∈ ball m (1 / 2 - δ) := by
      rw [mem_ball, dist_eq_norm]
      have h1 := norm_add_le (Φ₂ x - x) (x - m)
      have h2 := norm_add_le (Φ₄ (Φ₂ x) - Φ₂ x) (Φ₂ x - m)
      rw [sub_add_sub_cancel] at h1 h2
      linarith
    have e2 := i₂ x (hone x x1)
    have e4 := (s₂.continuous.tendsto x).eventually (i₄ _ (hone _ x2))
    have e1 := ((s₄.continuous.comp s₂.continuous).tendsto x).eventually (i₁ _ (hone _ x4))
    have hΨ : Ψ =ᶠ[𝓝 x] fun y => (k : ℝ)⁻¹ • S ε ((k : ℝ) • y) := by
      filter_upwards [e2, e4, e1] with y y2 y4 y1
      have z2 : Φ₂ y = (k : ℝ)⁻¹ • shear c2 b2 ε ((k : ℝ) • y) :=
        y2.trans (rescaled_shear c2 b2 ε hk y)
      have z4 : Φ₄ (Φ₂ y) = (k : ℝ)⁻¹ • shear c4 b4 (ε ^ 2) ((k : ℝ) • Φ₂ y) :=
        y4.trans (rescaled_shear c4 b4 (ε ^ 2) hk _)
      have z1 : Φ₁ (Φ₄ (Φ₂ y)) = (k : ℝ)⁻¹ • shear c1 b1 ε ((k : ℝ) • Φ₄ (Φ₂ y)) :=
        y1.trans (rescaled_shear c1 b1 ε hk _)
      change Φ₁ (Φ₄ (Φ₂ y)) = _
      rw [z1, z4, z2, smul_inv_smul₀ hk', smul_inv_smul₀ hk', S]
    have hS := (hasFDerivAt_S ε ((k : ℝ) • x)).comp x ((hasFDerivAt_id x).const_smul (k : ℝ))
    have hS' := (lin F0).hasFDerivAt.comp x (hS.const_smul (k : ℝ)⁻¹)
    have hu : u =ᶠ[𝓝 x] fun y => lin F0 ((k : ℝ)⁻¹ • S ε ((k : ℝ) • y)) :=
      hΨ.mono fun y hy => congrArg (lin F0) hy
    rw [grad_φ, gradU]
    refine grad_of_hasFDerivAt ((HasFDerivAt.congr_of_eventuallyEq ?_ hu))
    refine HasFDerivAt.congr_fderiv hS' ?_
    rw [← lin_comp]
    ext y i
    simp [mulVec_smul, smul_smul, inv_mul_cancel₀ hk']
  -- pointwise energy bound
  have hper0 : ∀ y, 0 ≤ c + T y := fun y => by
    refine le_trans (N_nonneg r ?_) (hbound y)
    rw [grad_φ]; exact det_gradU _ _ _
  let D : Set E3 := (ball m (1 / 2 - 2 * δ))ᶜ
  have hDm : MeasurableSet D := measurableSet_ball.compl
  have hpt : ∀ x, N r (grad u x) ≤ (c + T ((k : ℝ) • x)) + D.indicator (fun _ => B) x := by
    intro x
    by_cases hx : x ∈ ball m (1 / 2 - 2 * δ)
    · rw [indicator_of_notMem (show x ∉ D from fun h => h hx), add_zero, hin x hx]
      exact hbound _
    · rw [indicator_of_mem (show x ∈ D from hx)]
      linarith [hNB _ (hentry x), hper0 ((k : ℝ) • x)]
  -- integration
  have hcont : Continuous fun x => N r (grad u x) := by
    have hg : Continuous (grad u) := by
      have h1 : Continuous (fderiv ℝ u) := cu.continuous_fderiv (by simp)
      exact continuous_matrix fun i j =>
        (continuous_apply i).comp (h1.clm_apply continuous_const)
    exact (continuous_N hr hr').comp hg
  have cTk : Continuous fun x : E3 => T ((k : ℝ) • x) := cT.comp (continuous_const_smul _)
  have iT : IntegrableOn (fun x : E3 => T ((k : ℝ) • x)) cube := cTk.integrableOn_Icc
  have ic : ∀ a : ℝ, IntegrableOn (fun _ : E3 => a) cube := fun a =>
    continuous_const.integrableOn_Icc
  have icT : IntegrableOn (fun x : E3 => c + T ((k : ℝ) • x)) cube := (ic c).add iT
  have iD : IntegrableOn (D.indicator fun _ : E3 => B) cube := (ic B).indicator hDm
  have hsub : ball m (1 / 2 - 2 * δ) ⊆ cube := by
    intro x hx
    rw [mem_ball, dist_pi_lt_iff (by linarith)] at hx
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · have := abs_lt.1 (hx i)
      simp only [m] at this
      simp only [Pi.zero_apply, Pi.one_apply]
      linarith [this.1, this.2]
  have hvol : volume.real (cube ∩ D) ≤ 12 * δ := by
    have e : cube ∩ D = cube \ ball m (1 / 2 - 2 * δ) := rfl
    have v1 : volume.real cube = 1 := by rw [measureReal_def, volume_cube]; simp
    have v2 : volume.real (ball m (1 / 2 - 2 * δ)) = (1 - 4 * δ) ^ 3 := by
      rw [measureReal_def, Real.volume_pi_ball _ (by linarith),
        ENNReal.toReal_ofReal (by have : 0 ≤ 1 / 2 - 2 * δ := by linarith
                                  positivity)]
      simp only [Fintype.card_fin]; ring
    rw [e, measureReal_diff hsub measurableSet_ball (by rw [volume_cube]; simp), v1, v2]
    nlinarith [sq_nonneg δ, mul_nonneg hδ.le (sq_nonneg δ)]
  have hle : ∫ x in cube, N r (grad u x) ≤ c + B * (12 * δ) := by
    calc ∫ x in cube, N r (grad u x)
        ≤ ∫ x in cube, ((c + T ((k : ℝ) • x)) + D.indicator (fun _ => B) x) :=
          setIntegral_mono hcont.integrableOn_Icc (icT.add iD) hpt
      _ = c + volume.real (cube ∩ D) * B := by
          rw [integral_add icT iD, integral_add (ic c) iT, hmean k hk, setIntegral_indicator hDm,
            setIntegral_const, setIntegral_const, measureReal_def, volume_cube]
          simp
      _ ≤ _ := by nlinarith
  -- the smooth inverse
  let G0 : M3 := diagonal ![4, 1, 1 / 4]
  have i0 : F0 * G0 = 1 := by
    rw [F0, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp
  have i0' : G0 * F0 = 1 := mul_eq_one_comm.1 i0
  let w : E3 → E3 := (J₂ ∘ (J₄ ∘ J₁)) ∘ lin G0
  have cw : ContDiff ℝ (⊤ : ℕ∞) w := (cJ₂.comp (cJ₄.comp cJ₁)).comp (lin G0).contDiff
  have wu : ∀ x, w (u x) = x := fun x => by
    change J₂ (J₄ (J₁ (G0 *ᵥ (F0 *ᵥ Φ₁ (Φ₄ (Φ₂ x)))))) = x
    rw [mulVec_mulVec, i0', one_mulVec, JΦ₁, JΦ₄, JΦ₂]
  have uw : ∀ y, u (w y) = y := fun y => by
    change F0 *ᵥ Φ₁ (Φ₄ (Φ₂ (J₂ (J₄ (J₁ (G0 *ᵥ y)))))) = y
    rw [ΦJ₂, ΦJ₄, ΦJ₁, mulVec_mulVec, i0, one_mulVec]
  refine ⟨u, cu, ⟨Function.bijective_iff_has_inverse.2 ⟨w, wu, uw⟩, w, cw, wu, uw⟩, ⟨tsupport θ, θ.hasCompactSupport, ?_, ?_⟩, hdet, hcont.integrableOn_Icc, ?_⟩
  · intro x hx i
    rw [hts, mem_closedBall, dist_pi_le_iff (by linarith)] at hx
    have := abs_le.1 (hx i)
    simp only [m] at this
    constructor <;> linarith [this.1, this.2]
  · intro x hx
    change F0 *ᵥ Φ₁ (Φ₄ (Φ₂ x)) = _
    rw [o₂ x hx, o₄ x hx, o₁ x hx]
  · rw [N_F0 hr]; linarith

end Morrey
