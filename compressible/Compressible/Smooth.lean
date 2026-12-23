import Mathlib
import Compressible.PosDet

/-! # The smooth, uniformly strongly rank-one convex version -/

open Matrix MeasureTheory Set Filter Topology

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "P3" => Fin 3 → Fin 3 → ℝ

/-- The energy symmetrised under `F ↦ -F`. -/
noncomputable def OW (R : ℝ) (F : M3) : ℝ := max (W R F + det F) (W R (-F) - det F)

lemma det_neg3 (F : M3) : det (-F) = -det F := by
  rw [det_neg, Fintype.card_fin]; ring

lemma continuous_OW {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) : Continuous (OW R) := by
  have h := continuous_W hR hR'
  have cd : Continuous fun F : M3 => det F := Continuous.matrix_det continuous_id
  exact (h.add cd).max ((h.comp continuous_neg).sub cd)

lemma OW_neg (R : ℝ) (F : M3) : OW R (-F) = OW R F := by
  rw [OW, OW, det_neg3, neg_neg, max_comm]
  congr 1; ring

lemma OW_rot (R : ℝ) {Q T : M3} (hQ : Q ∈ SO) (hT : T ∈ SO) (F : M3) :
    OW R (Q * F * T) = OW R F := by
  have e : -(Q * F * T) = Q * (-F) * T := by rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [OW, OW, e, W_iso R hQ hT, W_iso R hQ hT, det_mul, det_mul, hQ.2, hT.2, one_mul, mul_one]

lemma orth_cases {Q : M3} (h : Qᵀ * Q = 1) : Q ∈ SO ∨ -Q ∈ SO := by
  have hd := congrArg det h
  rw [det_mul, det_transpose, det_one] at hd
  rcases mul_self_eq_one_iff.1 hd with e | e
  · exact Or.inl ⟨h, e⟩
  · exact Or.inr ⟨by simpa using h, by rw [det_neg3, e, neg_neg]⟩

lemma OW_orth (R : ℝ) {Q T : M3} (hQ : Qᵀ * Q = 1) (hT : Tᵀ * T = 1) (F : M3) :
    OW R (Q * F * T) = OW R F := by
  rcases orth_cases hQ with h1 | h1 <;> rcases orth_cases hT with h2 | h2
  · exact OW_rot R h1 h2 F
  · rw [← OW_rot R h1 h2 F, ← OW_neg]; congr 1; rw [Matrix.mul_neg]
  · rw [← OW_rot R h1 h2 F, ← OW_neg]; congr 1; rw [Matrix.neg_mul, Matrix.neg_mul]
  · rw [← OW_rot R h1 h2 F]; congr 1; simp

lemma OW_convex {R : ℝ} (hW : ∀ (F : M3) (a b : E3),
    ConvexOn ℝ univ fun s : ℝ => W R (F + s • vecMulVec a b)) (F : M3) (a b : E3) :
    ConvexOn ℝ univ fun s : ℝ => OW R (F + s • vecMulVec a b) := by
  have hdet := det_rankOne F a b
  generalize b ⬝ᵥ (adjugate F *ᵥ a) = β at hdet
  have aff : ∀ c d : ℝ, ConvexOn ℝ univ fun s : ℝ => c + s * d := by
    intro c d
    refine ⟨convex_univ, fun x _ y _ p q _ _ hpq => ?_⟩
    obtain rfl : q = 1 - p := by linarith
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have h1 := (hW F a b).add (aff (det F) β)
  have h2 := (hW (-F) (-a) b).add (aff (-det F) (-β))
  refine (h1.sup h2).congr fun s _ => ?_
  have e : -(F + s • vecMulVec a b) = -F + s • vecMulVec (-a) b := by
    ext i j; simp [vecMulVec_apply]; ring
  simp only [OW, e, hdet, Pi.sup_apply, Pi.add_apply]
  congr 1
  ring

/-! ### The kernel -/

noncomputable def gk (η : ℝ) (G : P3) : ℝ :=
  Real.smoothTransition (1 - frobSq (Matrix.of G) / η ^ 2)

lemma contDiff_frob : ContDiff ℝ (⊤ : ℕ∞) fun G : P3 => frobSq (Matrix.of G) := by
  unfold frobSq
  simp only [Matrix.of_apply]
  fun_prop

lemma contDiff_gk (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gk η) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_frob.div_const _))

lemma gk_nonneg (η : ℝ) (G : P3) : 0 ≤ gk η G := Real.smoothTransition.nonneg _

lemma gk_support {η : ℝ} (hη : 0 < η) {G : P3} (h : gk η G ≠ 0) : ‖G‖ ≤ η := by
  have h1 : 0 < 1 - frobSq (Matrix.of G) / η ^ 2 := by
    by_contra hle
    exact h (Real.smoothTransition.zero_of_nonpos (not_lt.1 hle))
  have h2 : frobSq (Matrix.of G) < η ^ 2 := by
    rwa [sub_pos, div_lt_one (by positivity)] at h1
  refine (pi_norm_le_iff_of_nonneg hη.le).2 fun i => (pi_norm_le_iff_of_nonneg hη.le).2 fun j => ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq (le_trans ?_ h2.le) hη.le
  exact (Finset.single_le_sum (f := fun j => (Matrix.of G) i j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i => ∑ j, (Matrix.of G) i j ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))

lemma gk_compact {η : ℝ} (hη : 0 < η) : HasCompactSupport (gk η) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : P3) η) fun G hG => ?_
  by_contra h
  exact hG (by rw [mem_closedBall_zero_iff]; exact gk_support hη h)

lemma gk_integrable {η : ℝ} (hη : 0 < η) : Integrable (gk η) :=
  (contDiff_gk η).continuous.integrable_of_hasCompactSupport (gk_compact hη)

lemma gk_int_pos {η : ℝ} (hη : 0 < η) : 0 < ∫ G, gk η G := by
  refine (contDiff_gk η).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (gk_compact hη) (gk_nonneg η) (x := 0) ?_
  have : gk η 0 = 1 := by simp [gk, frobSq]
  rw [this]; exact one_ne_zero

/-- Two-sided multiplication as a linear map. -/
noncomputable def TT (Q T : M3) : P3 →ₗ[ℝ] P3 where
  toFun G := Matrix.of.symm (Q * Matrix.of G * T)
  map_add' G H := by
    change (Q * (Matrix.of G + Matrix.of H) * T : M3) = Q * Matrix.of G * T + Q * Matrix.of H * T
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' s G := by
    change (Q * (s • Matrix.of G) * T : M3) = s • (Q * Matrix.of G * T)
    rw [Matrix.mul_smul, Matrix.smul_mul]

lemma of_TT (Q T : M3) (G : P3) : Matrix.of (TT Q T G) = Q * Matrix.of G * T := rfl

lemma frobSq_neg (F : M3) : frobSq (-F) = frobSq F := by simp [frobSq]

lemma frobSq_orth {Q T : M3} (hQ : Qᵀ * Q = 1) (hT : Tᵀ * T = 1) (F : M3) :
    frobSq (Q * F * T) = frobSq F := by
  rcases orth_cases hQ with h1 | h1 <;> rcases orth_cases hT with h2 | h2
  · exact frobSq_iso h1 h2 F
  · rw [← frobSq_iso h1 h2 F, ← frobSq_neg]; congr 1; rw [Matrix.mul_neg]
  · rw [← frobSq_iso h1 h2 F, ← frobSq_neg]; congr 1; rw [Matrix.neg_mul, Matrix.neg_mul]
  · rw [← frobSq_iso h1 h2 F]; congr 1; simp

/-- Orthogonal changes of variables preserve integrals. -/
lemma integral_TT {Q T : M3} (hQ : Qᵀ * Q = 1) (hT : Tᵀ * T = 1) {f : P3 → ℝ}
    (hf : Continuous f) : ∫ G, f (TT Q T G) = ∫ G, f G := by
  have hinv : (TT Qᵀ Tᵀ).comp (TT Q T) = LinearMap.id := by
    refine LinearMap.ext fun G => ?_
    change (Qᵀ * (Q * Matrix.of G * T) * Tᵀ : M3) = Matrix.of G
    calc _ = (Qᵀ * Q) * Matrix.of G * (T * Tᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ, mul_eq_one_comm.1 hT, Matrix.one_mul, Matrix.mul_one]
  have hdet : LinearMap.det (TT Q T) ≠ 0 := by
    intro h
    have := congrArg LinearMap.det hinv
    rw [LinearMap.det_comp, h, mul_zero, LinearMap.det_id] at this
    exact zero_ne_one this
  have cT : Continuous (TT Q T) := (TT Q T).continuous_of_finiteDimensional
  have key : ∀ {g : P3 → ℝ}, Continuous g →
      ∫ G, g (TT Q T G) = |(LinearMap.det (TT Q T))⁻¹| * ∫ G, g G := by
    intro g hg
    have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure P3) hdet
    have h2 := integral_map (μ := (volume : Measure P3)) cT.aemeasurable
      (f := g) hg.aestronglyMeasurable
    rw [← h2, h1, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  have hg := key (contDiff_gk 1).continuous
  have e : ∀ G, gk 1 (TT Q T G) = gk 1 G := fun G => by
    rw [gk, gk, of_TT, frobSq_orth hQ hT]
  simp only [e] at hg
  have hp := gk_int_pos one_pos
  have h1 : |(LinearMap.det (TT Q T))⁻¹| = 1 := by
    have : (|(LinearMap.det (TT Q T))⁻¹| - 1) * ∫ G, gk 1 G = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hp.ne'
  rw [key hf, h1, one_mul]

/-- The mollified energy, plus a small multiple of `|F|²`. -/
noncomputable def VV (R η μ : ℝ) (F : M3) : ℝ :=
  (∫ G : P3, gk η G)⁻¹ * (∫ G : P3, gk η G * OW R (F - Matrix.of G)) + μ / 2 * frobSq F

section
variable {R η μ : ℝ}

lemma integrand_integrable (hR : 0 < R) (hR' : R ≤ 1 / 260) (hη : 0 < η) (F : M3) :
    Integrable fun G : P3 => gk η G * OW R (F - Matrix.of G) := by
  have c : Continuous fun G : P3 => gk η G * OW R (F - Matrix.of G) :=
    (contDiff_gk η).continuous.mul ((continuous_OW hR hR').comp (continuous_const.sub continuous_id))
  exact c.integrable_of_hasCompactSupport ((gk_compact hη).mul_right)

lemma VV_smooth (hR : 0 < R) (hR' : R ≤ 1 / 260) (hη : 0 < η) :
    ContDiff ℝ (⊤ : ℕ∞) fun G : P3 => VV R η μ (Matrix.of G) := by
  have c : Continuous fun G : P3 => OW R (Matrix.of G) := (continuous_OW hR hR').comp continuous_id
  have h := (gk_compact hη).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (μ := volume) (n := (⊤ : ℕ∞)) (contDiff_gk η) c.locallyIntegrable
  exact (contDiff_const.mul h).add (contDiff_const.mul contDiff_frob)

lemma VV_orth (hR : 0 < R) (hR' : R ≤ 1 / 260) {Q T : M3} (hQ : Qᵀ * Q = 1) (hT : Tᵀ * T = 1)
    (F : M3) : VV R η μ (Q * F * T) = VV R η μ F := by
  have c : Continuous fun G : P3 => gk η G * OW R (Q * F * T - Matrix.of G) :=
    (contDiff_gk η).continuous.mul ((continuous_OW hR hR').comp (continuous_const.sub continuous_id))
  have h := integral_TT hQ hT c
  have e : ∀ G : P3, gk η (TT Q T G) * OW R (Q * F * T - Matrix.of (TT Q T G))
      = gk η G * OW R (F - Matrix.of G) := by
    intro G
    rw [gk, of_TT, frobSq_orth hQ hT, ← Matrix.sub_mul, ← Matrix.mul_sub, OW_orth R hQ hT]; rfl
  simp only [e] at h
  rw [VV, VV, frobSq_orth hQ hT, ← h]

lemma VV_line_convex (hR : 0 < R) (hR' : R ≤ 1 / 260) (hη : 0 < η)
    (hW : ∀ (F : M3) (a b : E3), ConvexOn ℝ univ fun s : ℝ => W R (F + s • vecMulVec a b))
    (F : M3) (a b : E3) : ConvexOn ℝ univ fun s : ℝ => VV R η 0 (F + s • vecMulVec a b) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
  simp only [VV, zero_div, zero_mul, add_zero, smul_eq_mul]
  have hi := integrand_integrable hR hR' hη
  have hc : 0 ≤ (∫ G : P3, gk η G)⁻¹ := (inv_pos.2 (gk_int_pos hη)).le
  have key : ∫ G : P3, gk η G * OW R (F + (p * x + q * y) • vecMulVec a b - Matrix.of G)
      ≤ p * (∫ G : P3, gk η G * OW R (F + x • vecMulVec a b - Matrix.of G))
        + q * ∫ G : P3, gk η G * OW R (F + y • vecMulVec a b - Matrix.of G) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi _).const_mul p) ((hi _).const_mul q)]
    refine integral_mono (hi _) (((hi _).const_mul p).add ((hi _).const_mul q)) fun G => ?_
    have h := (OW_convex hW (F - Matrix.of G) a b).2 (mem_univ x) (mem_univ y) hp hq hpq
    simp only [smul_eq_mul] at h
    have e : ∀ s : ℝ, F - Matrix.of G + s • vecMulVec a b = F + s • vecMulVec a b - Matrix.of G :=
      fun s => by abel
    rw [e, e, e] at h
    have := mul_le_mul_of_nonneg_left h (gk_nonneg η G)
    simp only [Pi.add_apply]
    linarith
  calc _ ≤ (∫ G : P3, gk η G)⁻¹ * _ := mul_le_mul_of_nonneg_left key hc
    _ = _ := by ring

lemma VV_strong (hR : 0 < R) (hR' : R ≤ 1 / 260) (hη : 0 < η)
    (hW : ∀ (F : M3) (a b : E3), ConvexOn ℝ univ fun s : ℝ => W R (F + s • vecMulVec a b))
    (F : M3) (a b : E3) : μ * (∑ i, a i ^ 2) * (∑ j, b j ^ 2)
      ≤ iteratedDeriv 2 (fun s : ℝ => VV R η μ (F + s • vecMulVec a b)) 0 := by
  let f : ℝ → ℝ := fun s => VV R η 0 (F + s • vecMulVec a b)
  have cl : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ => (Matrix.of.symm F + s • Matrix.of.symm (vecMulVec a b) : P3) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have cf : ContDiff ℝ (⊤ : ℕ∞) f := (VV_smooth (μ := 0) hR hR' hη).comp cl
  have hconv : ConvexOn ℝ univ f := VV_line_convex hR hR' hη hW F a b
  have d1 : Differentiable ℝ f := cf.differentiable (by simp)
  have c1 : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
    have := ContDiff.iterate_deriv 1 cf
    simpa using this
  have d2 : Differentiable ℝ (deriv f) := c1.differentiable (by simp)
  have hmono : Monotone (deriv f) := by
    have := hconv.monotoneOn_deriv fun x _ => d1 x
    exact monotoneOn_univ.1 this
  have hnn : 0 ≤ deriv (deriv f) 0 := hmono.deriv_nonneg
  let c₀ := frobSq F
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = 2 * ∑ i, ∑ j, F i j * (a i * b j) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := ⟨_, rfl⟩
  have e : (fun s : ℝ => VV R η μ (F + s • vecMulVec a b))
      = fun s => f s + μ / 2 * (c₀ + s * c₁ + s ^ 2 * c₂) := by
    funext s
    simp only [f, VV]
    rw [frobSq_rankOne, ← hc₁, ← hc₂]; simp [c₀]
  have D1 : deriv (fun s => f s + μ / 2 * (c₀ + s * c₁ + s ^ 2 * c₂))
      = fun s => deriv f s + μ / 2 * (c₁ + 2 * s * c₂) := by
    funext s
    have h := (d1 s).hasDerivAt.add ((((hasDerivAt_id s).mul_const c₁).const_add c₀).add
      (((hasDerivAt_id s).pow 2).mul_const c₂) |>.const_mul (μ / 2))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv.trans ?_
    · simp
    · simp
  have D2 : deriv (fun s => deriv f s + μ / 2 * (c₁ + 2 * s * c₂)) 0
      = deriv (deriv f) 0 + μ * c₂ := by
    have h := (d2 0).hasDerivAt.add ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c₂
      |>.const_add c₁).const_mul (μ / 2))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv.trans ?_
    · simp
    · simp; ring
  rw [e, iteratedDeriv_succ, iteratedDeriv_one, D1, D2, mul_assoc, ← hc₂]
  linarith

/-- `V` is uniformly close to `OW` on bounded sets. -/
lemma VV_close (hR : 0 < R) (hR' : R ≤ 1 / 260) (M : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ η > 0, ∃ μ > 0, ∀ F : M3, (∀ i j, |F i j| ≤ M) → |VV R η μ F - OW R F| ≤ σ := by
  have c : Continuous fun G : P3 => OW R (Matrix.of G) := (continuous_OW hR hR').comp continuous_id
  have hu := (isCompact_closedBall (0 : P3) (|M| + 1)).uniformContinuousOn_of_continuous
    c.continuousOn
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 hu (σ / 2) (by positivity)
  let η := min (δ / 2) 1
  have hη : 0 < η := by positivity
  let μ := σ / (9 * M ^ 2 + 1)
  have hμ : 0 < μ := by positivity
  refine ⟨η, hη, μ, hμ, fun F hF => ?_⟩
  have hp := gk_int_pos hη
  have hFn : ‖(Matrix.of.symm F : P3)‖ ≤ |M| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => (hF i j).trans (le_abs_self _)
  have hpt : ∀ G : P3, |gk η G * OW R (F - Matrix.of G) - gk η G * OW R F| ≤ gk η G * (σ / 2) := by
    intro G
    rw [← mul_sub, abs_mul, abs_of_nonneg (gk_nonneg η G)]
    by_cases h0 : gk η G = 0
    · rw [h0]; simp
    refine mul_le_mul_of_nonneg_left ?_ (gk_nonneg η G)
    have hG := gk_support hη h0
    have h1 : ‖(Matrix.of.symm F - G : P3)‖ ≤ |M| + 1 :=
      (norm_sub_le _ _).trans (add_le_add hFn (hG.trans (min_le_right _ _)))
    have := H (Matrix.of.symm F - G : P3) (mem_closedBall_zero_iff.2 h1) (Matrix.of.symm F)
      (mem_closedBall_zero_iff.2 (hFn.trans (by linarith))) (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact lt_of_le_of_lt (hG.trans (min_le_left _ _)) (by linarith))
    rw [Real.dist_eq] at this
    exact this.le
  have i1 := integrand_integrable hR hR' hη F
  have i2 : Integrable fun G : P3 => gk η G * OW R F := (gk_integrable hη).mul_const _
  have hint : |(∫ G : P3, gk η G * OW R (F - Matrix.of G)) - (∫ G : P3, gk η G) * OW R F|
      ≤ (∫ G : P3, gk η G) * (σ / 2) := by
    rw [← integral_mul_const, ← integral_mul_const, ← integral_sub i1 i2]
    have h3 := norm_integral_le_of_norm_le (f := fun G : P3 =>
      gk η G * OW R (F - Matrix.of G) - gk η G * OW R F) ((gk_integrable hη).mul_const (σ / 2))
      (Eventually.of_forall hpt)
    exact h3
  have hfr : μ / 2 * frobSq F ≤ σ / 2 := by
    have hs : ∀ i j, F i j ^ 2 ≤ M ^ 2 := fun i j => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hF i j) 2
    have h9 : frobSq F ≤ 9 * M ^ 2 := by
      simp only [frobSq, Fin.sum_univ_three]
      linarith [hs 0 0, hs 0 1, hs 0 2, hs 1 0, hs 1 1, hs 1 2, hs 2 0, hs 2 1, hs 2 2]
    have e : μ * (9 * M ^ 2 + 1) = σ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hfr0 : 0 ≤ μ / 2 * frobSq F := mul_nonneg (by positivity) (frobSq_nonneg F)
  have hmain : |(∫ G : P3, gk η G)⁻¹ * (∫ G : P3, gk η G * OW R (F - Matrix.of G)) - OW R F|
      ≤ σ / 2 := by
    generalize (∫ G : P3, gk η G * OW R (F - Matrix.of G)) = I at *
    generalize (∫ G : P3, gk η G) = J at *
    have e : J⁻¹ * I - OW R F = J⁻¹ * (I - J * OW R F) := by field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
    exact hint
  have := abs_le.1 hmain
  rw [VV, abs_le]
  constructor <;> linarith [this.1, this.2]

end

/-! ### The competitor for the symmetrised energy -/

lemma lam_neg_F0 : lam (-F0) = ![-1, 2, 3] := by
  have e : -F0 = diagonal ![-1, 2, 3] * 1 * diagonal ![1, -1, -1] := by
    rw [Matrix.mul_one, diagonal_mul_diagonal, F0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e' : -F0 = 1 * diagonal ![-1, 2, 3] * diagonal ![1, -1, -1] := by
    rw [e, Matrix.mul_one, Matrix.one_mul]
  rw [e', lam_iso SO_one signR, lam_diagonal (by norm_num [Ord])]

lemma OW_near_F0 {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) : OW R F0 = 6 ∧
    ∃ η > 0, ∀ G : M3, (∀ i j, |G i j| < η) → OW R (F0 + G) = W R (F0 + G) + det (F0 + G) := by
  have hlt : W R (-F0) - det F0 < W R F0 + det F0 := by
    have d : dd1 (-F0) = -2 ∧ dd2 (-F0) = 0 ∧ dd3 (-F0) = 0 := by
      simp only [dd1, dd2, dd3, lam_neg_F0]; norm_num
    have hn : ¬ nd (-F0) < R := by
      rw [nd, d.1, d.2.1, d.2.2]; norm_num; linarith
    have hW : W R (-F0) = 1 / 2 - R / 10 := by
      unfold W
      rw [if_neg hn, PF, Pd, d.1, d.2.1, d.2.2]; norm_num
    rw [hW, W_F0 hR, det_F0]; linarith
  refine ⟨?_, ?_⟩
  · rw [OW, max_eq_left hlt.le, W_F0 hR, det_F0, zero_add]
  · have h := continuous_W hR hR'
    have cd : Continuous fun F : M3 => det F := Continuous.matrix_det continuous_id
    have hev : ∀ᶠ F in 𝓝 F0, W R (-F) - det F < W R F + det F :=
      ((h.comp continuous_neg).sub cd).continuousAt.eventually_lt (h.add cd).continuousAt hlt
    obtain ⟨η, hη, H⟩ := exists_entries hev
    exact ⟨η, hη, fun G hG => max_eq_left (H G hG).le⟩

theorem OW_competitor {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) :
    ∃ φ, TestField φ ∧ (∀ x i j, |grad φ x i j| < 1) ∧
      IntegrableOn (fun x => OW R (F0 + grad φ x)) cube ∧
      ∫ x in cube, OW R (F0 + grad φ x) < OW R F0 := by
  obtain ⟨h6, η₁, hη₁, hO⟩ := OW_near_F0 hR hR'
  obtain ⟨η₂, hη₂, hW⟩ := exists_W_eq hR
  obtain ⟨ε, γ, hγ, e1, e2, e3, e4⟩ :=
    periodic_energy (show 0 < min (η₁ / 2) (min η₂ (1 / 2)) by positivity)
  obtain ⟨M, hM0, hM⟩ := ψ_bound ε
  refine cutoff (continuous_OW hR hR') F0 (contDiff_ψ ε) hM hM0
    (show (0 : ℝ) ≤ 1 / 2 by positivity)
    (fun x i j => (e1 x i j).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
    ((continuous_osc LE1 LE2 LE3 LE4 ε).add (continuous_osc LJ1 LJ2 LJ3 LJ4 ε))
    (c := 6 - 2 * γ) (by rw [h6]; linarith) (fun x => ?_) (fun k hk => ?_)
  · rw [hO _ fun i j => (e1 x i j).trans_lt ((min_le_left _ _).trans_lt (by linarith)),
      hW _ ((e2 x).trans ((min_le_right _ _).trans (min_le_left _ _)))]
    have := e3 x
    have := e4 x
    simp only [Pi.add_apply]
    linarith
  · have i : ∀ a b c d, IntegrableOn (fun x : E3 => osc a b c d ε ((k : ℝ) • x)) cube :=
      fun a b c d => ((continuous_osc a b c d ε).comp (continuous_const_smul (k : ℝ))).integrableOn_Icc
    simp only [Pi.add_apply]
    rw [integral_add (i _ _ _ _) (i _ _ _ _), avg_osc LE1_ok LE2_ok LE3_ok LE4_ok ε hk,
      avg_osc LJ1_ok LJ2_ok LJ3_ok LJ4_ok ε hk, add_zero]

/-- Statement (ii). -/
theorem compressible_smooth :
    ∃ V : Matrix (Fin 3) (Fin 3) ℝ → ℝ,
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
          + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i) < V (diagonal ![1, 2, 3]) := by
  obtain ⟨R, h0, h1, hconv⟩ := W_rankOne_convex
  have hW := hconv R h0 le_rfl
  obtain ⟨φ, ⟨c1, c2, c3⟩, he, hint, hlt⟩ := OW_competitor h0 h1
  let σ := (OW R F0 - ∫ x in cube, OW R (F0 + grad φ x)) / 4
  have hσ : 0 < σ := by simp only [σ]; linarith
  obtain ⟨η, hη, μ, hμ, hV⟩ := VV_close h0 h1 4 hσ
  have b0 : ∀ i j, |F0 i j| ≤ 3 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [F0]
  have cV : Continuous (VV R η μ) := (VV_smooth (μ := μ) h0 h1 hη).continuous
  have hi : IntegrableOn (fun x => VV R η μ (F0 + grad φ x)) cube :=
    (cV.comp (continuous_const.add (continuous_grad c1))).integrableOn_Icc
  refine ⟨VV R η μ, VV_smooth h0 h1 hη, fun Q₁ Q₂ F a b => VV_orth h0 h1 a b F,
    ⟨μ, hμ, VV_strong h0 h1 hη hW⟩, φ, c1, c2, c3, hi, ?_⟩
  have hs : IntegrableOn (fun _ : E3 => σ) cube := continuous_const.integrableOn_Icc
  have hle : ∫ x in cube, VV R η μ (F0 + grad φ x)
      ≤ (∫ x in cube, OW R (F0 + grad φ x)) + σ := by
    have h2 : ∫ x in cube, (OW R (F0 + grad φ x) + σ)
        = (∫ x in cube, OW R (F0 + grad φ x)) + σ := by
      rw [integral_add hint hs, setIntegral_const, measureReal_def, volume_cube]; simp
    rw [← h2]
    refine setIntegral_mono hi (hint.add hs) fun x => ?_
    have := (abs_le.1 (hV (F0 + grad φ x) fun i j => by
      rw [Matrix.add_apply]
      exact (abs_add_le _ _).trans (by linarith [b0 i j, he x i j]))).2
    change VV R η μ (F0 + grad φ x) ≤ OW R (F0 + grad φ x) + σ
    linarith
  have hF := (abs_le.1 (hV F0 fun i j => (b0 i j).trans (by norm_num))).1
  have h4 : 4 * σ = OW R F0 - ∫ x in cube, OW R (F0 + grad φ x) := by simp only [σ]; ring
  change ∫ x in cube, VV R η μ (F0 + grad φ x) < VV R η μ F0
  linarith

end Morrey
