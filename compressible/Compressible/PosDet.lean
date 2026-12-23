import Mathlib
import Compressible.Energy

/-! # The version on matrices of positive determinant -/

open Matrix MeasureTheory Set Filter Topology

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- `|F|² - 3 - 2 log det F`. -/
noncomputable def qq (F : M3) : ℝ := frobSq F - 3 - 2 * Real.log (det F)

noncomputable def NN (R : ℝ) (F : M3) : ℝ := max (W R F + 4) (1 / 10 * qq F)

lemma continuous_frobSq : Continuous frobSq := by
  unfold frobSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_entry i j).pow 2

lemma frobSq_lam (F : M3) : frobSq F = lam F 0 ^ 2 + lam F 1 ^ 2 + lam F 2 ^ 2 := by
  have h1 := lam_chi F 1
  have h2 := lam_chi F (-1)
  have h3 := (lam_spec F).2.1
  rw [h3] at h1 h2
  linear_combination (-1 / 2) * h1 - (1 / 2) * h2

lemma frobSq_iso {Q T : M3} (hQ : Q ∈ SO) (hT : T ∈ SO) (F : M3) :
    frobSq (Q * F * T) = frobSq F := by
  rw [frobSq_lam, frobSq_lam F, lam_iso hQ hT]

lemma continuousOn_qq : ContinuousOn qq {F | 0 < det F} := by
  unfold qq
  exact (continuous_frobSq.continuousOn.sub continuousOn_const).sub (continuousOn_const.mul
    ((Continuous.matrix_det continuous_id).continuousOn.log fun F hF => (ne_of_gt hF)))

lemma lam_ne_zero {F : M3} (hF : 0 < det F) (i : Fin 3) : lam F i ≠ 0 := by
  rw [(lam_spec F).2.1] at hF
  intro h
  fin_cases i <;> simp at h <;> rw [h] at hF <;> simp at hF

lemma qq_lam {F : M3} (hF : 0 < det F) : qq F =
    (lam F 0 ^ 2 - 1 - Real.log (lam F 0 ^ 2)) + (lam F 1 ^ 2 - 1 - Real.log (lam F 1 ^ 2))
      + (lam F 2 ^ 2 - 1 - Real.log (lam F 2 ^ 2)) := by
  have h := lam_ne_zero hF
  rw [qq, frobSq_lam, (lam_spec F).2.1, Real.log_mul (mul_ne_zero (h 0) (h 1)) (h 2),
    Real.log_mul (h 0) (h 1), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

lemma term_nonneg {x : ℝ} (hx : x ≠ 0) : 0 ≤ x ^ 2 - 1 - Real.log (x ^ 2) := by
  have := Real.log_le_sub_one_of_pos (show 0 < x ^ 2 by positivity)
  linarith

lemma qq_nonneg {F : M3} (hF : 0 < det F) : 0 ≤ qq F := by
  have h := lam_ne_zero hF
  rw [qq_lam hF]
  linarith [term_nonneg (h 0), term_nonneg (h 1), term_nonneg (h 2)]

lemma orth_of_qq {F : M3} (hF : 0 < det F) (hq : qq F ≤ 0) : Fᵀ * F = 1 := by
  have h := lam_ne_zero hF
  rw [qq_lam hF] at hq
  have t0 := term_nonneg (h 0); have t1 := term_nonneg (h 1); have t2 := term_nonneg (h 2)
  have one : ∀ {x : ℝ}, x ≠ 0 → x ^ 2 - 1 - Real.log (x ^ 2) ≤ 0 → x ^ 2 = 1 := by
    intro x hx hle
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (show 0 < x ^ 2 by positivity) hne
    linarith
  have e0 := one (h 0) (by linarith)
  have e1 := one (h 1) (by linarith)
  have e2 := one (h 2) (by linarith)
  obtain ⟨Q, T, l, hQ, hT, hl, hFe⟩ := exists_svd F hF.ne'
  have hL : lam F = l := by rw [hFe, lam_iso hQ hT, lam_diagonal hl]
  rw [hL] at e0 e1 e2
  have hd : diagonal l * diagonal l = (1 : M3) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    fin_cases i
    · simpa [sq] using e0
    · simpa [sq] using e1
    · simpa [sq] using e2
  calc Fᵀ * F = Tᵀ * diagonal l * (Qᵀ * Q) * diagonal l * T := by
        rw [hFe]; simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = Tᵀ * (diagonal l * diagonal l) * T := by
        rw [hQ.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hd, Matrix.mul_one, hT.1]

lemma NN_rotation {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) {F : M3} (hF : F ∈ SO) :
    NN R F = 0 := by
  have hl : lam F = ![1, 1, 1] := by
    have h := lam_iso hF SO_one (1 : M3)
    rw [Matrix.mul_one, Matrix.mul_one] at h
    rw [h, ← lam_diagonal ord111]
    congr 1
    rw [← diagonal_one]; congr 1; funext i; fin_cases i <;> rfl
  have hq : qq F = 0 := by
    rw [qq, frobSq_lam, hl, hF.2]; norm_num
  have d : dd1 F = 0 ∧ dd2 F = -1 ∧ dd3 F = -2 := by
    simp only [dd1, dd2, dd3, hl]; norm_num
  have hn : ¬ nd F < R := by
    rw [nd, d.1, d.2.1, d.2.2]; norm_num; linarith
  have hW : W R F = -1 - 4 + 3 / 4 - R / 10 := by
    unfold W
    rw [if_neg hn, PF, Pd, d.1, d.2.1, d.2.2]; norm_num
  rw [NN, hq, hW, mul_zero]
  exact max_eq_right (by linarith)

lemma NN_nonneg (R : ℝ) {F : M3} (hF : 0 < det F) : 0 ≤ NN R F :=
  le_max_of_le_right (mul_nonneg (by norm_num) (qq_nonneg hF))

lemma NN_eq_zero_iff {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) {F : M3} (hF : 0 < det F) :
    NN R F = 0 ↔ Fᵀ * F = 1 := by
  constructor
  · intro h
    have : 1 / 10 * qq F ≤ 0 := h ▸ le_max_right _ _
    exact orth_of_qq hF (by linarith)
  · intro h
    refine NN_rotation hR hR' ⟨h, ?_⟩
    have := congrArg det h
    rw [det_mul, det_transpose, det_one] at this
    nlinarith

lemma NN_det (R C : ℝ) : ∃ δ > 0, ∀ F : M3, 0 < det F → det F < δ → C < NN R F := by
  refine ⟨Real.exp (-(10 * |C| + 4) / 2), Real.exp_pos _, fun F h0 h1 => ?_⟩
  refine lt_max_of_lt_right ?_
  have h2 : Real.log (det F) < -(10 * |C| + 4) / 2 := by
    rwa [Real.log_lt_iff_lt_exp h0]
  have h3 := frobSq_nonneg F
  have h4 := le_abs_self C
  unfold qq; linarith

lemma NN_growth (R C : ℝ) : ∃ M, ∀ F : M3, 0 < det F → M < √(∑ i, ∑ j, F i j ^ 2) → C < NN R F := by
  refine ⟨√(20 * |C| + 10), fun F h0 h1 => lt_max_of_lt_right ?_⟩
  have hf : 20 * |C| + 10 < frobSq F := (Real.sqrt_lt_sqrt_iff (by positivity)).1 h1
  have h := lam_ne_zero h0
  have t : ∀ {x : ℝ}, x ≠ 0 → x ^ 2 / 2 - 1 ≤ x ^ 2 - 1 - Real.log (x ^ 2) := by
    intro x hx
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ 2 / 2 by positivity)
    rw [Real.log_div (by positivity) two_ne_zero] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have := le_abs_self C
  rw [frobSq_lam] at hf
  rw [qq_lam h0]
  linarith [t (h 0), t (h 1), t (h 2)]

lemma NN_convex {R : ℝ} (hW : ∀ (F : M3) (a b : E3),
    ConvexOn ℝ univ fun s : ℝ => W R (F + s • vecMulVec a b)) (F : M3) (a b : E3) :
    ConvexOn ℝ {s : ℝ | 0 < det (F + s • vecMulVec a b)}
      fun s : ℝ => NN R (F + s • vecMulVec a b) := by
  have hdet := det_rankOne F a b
  generalize b ⬝ᵥ (adjugate F *ᵥ a) = β at hdet
  have hset : Convex ℝ {s : ℝ | 0 < det (F + s • vecMulVec a b)} := by
    intro x hx y hy p q hp hq hpq
    simp only [mem_ofPred_eq, hdet, smul_eq_mul] at hx hy ⊢
    obtain rfl : q = 1 - p := by linarith
    rcases eq_or_lt_of_le hp with rfl | hp'
    · simpa using hy
    · nlinarith [mul_pos hp' hx, mul_nonneg hq hy.le]
  have h1 := (hW F a b).subset (subset_univ _) hset
  have h2 : ConvexOn ℝ {s : ℝ | 0 < det (F + s • vecMulVec a b)}
      fun s : ℝ => frobSq (F + s • vecMulVec a b) :=
    (convexOn_frobSq_rankOne F a b).subset (subset_univ _) hset
  refine ⟨hset, fun x hx y hy p q hp hq hpq => ?_⟩
  have k1 := h1.2 hx hy hp hq hpq
  have k2 := h2.2 hx hy hp hq hpq
  have k3 := strictConcaveOn_log_Ioi.concaveOn.2 (show det (F + x • vecMulVec a b) ∈ Ioi 0 from hx)
    (show det (F + y • vecMulVec a b) ∈ Ioi 0 from hy) hp hq hpq
  have e : p • det (F + x • vecMulVec a b) + q • det (F + y • vecMulVec a b)
      = det (F + (p • x + q • y) • vecMulVec a b) := by
    simp only [hdet, smul_eq_mul]
    obtain rfl : q = 1 - p := by linarith
    ring
  rw [e] at k3
  simp only [smul_eq_mul] at k1 k2 k3 ⊢
  have m1 := mul_le_mul_of_nonneg_left (le_max_left (W R (F + x • vecMulVec a b) + 4)
    (1 / 10 * qq (F + x • vecMulVec a b))) hp
  have m2 := mul_le_mul_of_nonneg_left (le_max_right (W R (F + x • vecMulVec a b) + 4)
    (1 / 10 * qq (F + x • vecMulVec a b))) hp
  have m3 := mul_le_mul_of_nonneg_left (le_max_left (W R (F + y • vecMulVec a b) + 4)
    (1 / 10 * qq (F + y • vecMulVec a b))) hq
  have m4 := mul_le_mul_of_nonneg_left (le_max_right (W R (F + y • vecMulVec a b) + 4)
    (1 / 10 * qq (F + y • vecMulVec a b))) hq
  refine max_le ?_ ?_
  · refine le_trans ?_ (add_le_add m1 m3)
    have : p * (W R (F + x • vecMulVec a b) + 4) + q * (W R (F + y • vecMulVec a b) + 4)
      = p * W R (F + x • vecMulVec a b) + q * W R (F + y • vecMulVec a b) + 4 * (p + q) := by ring
    rw [this, hpq]; linarith
  · refine le_trans ?_ (add_le_add m2 m4)
    simp only [qq]
    obtain rfl : q = 1 - p := by linarith
    nlinarith

/-- Neighbourhoods in terms of entries. -/
lemma exists_entries {p : M3 → Prop} {A : M3} (h : ∀ᶠ F in 𝓝 A, p F) :
    ∃ η > 0, ∀ G : M3, (∀ i j, |G i j| < η) → p (A + G) := by
  obtain ⟨η, hη, H⟩ := (Metric.eventually_nhds_iff (α := Fin 3 → Fin 3 → ℝ)).1 h
  refine ⟨η, hη, fun G hG => H ?_⟩
  refine (dist_pi_lt_iff (f := (A + G : M3)) (g := A) hη).2 fun i => ?_
  refine (dist_pi_lt_iff hη).2 fun j => ?_
  have : (A + G) i j - A i j = G i j := by simp
  change |(A + G) i j - A i j| < η
  rw [this]; exact hG i j

lemma det_F0 : det F0 = 6 := by simp [F0, Fin.prod_univ_three]; norm_num

lemma NN_near_F0 {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) :
    ∃ η > 0, ∀ G : M3, (∀ i j, |G i j| < η) → 0 < det (F0 + G) ∧ NN R (F0 + G) = W R (F0 + G) + 4 := by
  have hq : 1 / 10 * qq F0 < W R F0 + 4 := by
    have h1 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    rw [W_F0 hR, qq, frobSq_lam, lam_F0, det_F0]
    norm_num
    linarith
  have hd : 0 < det F0 := by rw [det_F0]; norm_num
  have cd : Continuous fun F : M3 => det F := Continuous.matrix_det continuous_id
  have ho : {F : M3 | 0 < det F} ∈ 𝓝 F0 := (isOpen_lt continuous_const cd).mem_nhds hd
  have c1 : ContinuousAt (fun F => 1 / 10 * qq F) F0 :=
    continuousAt_const.mul (continuousOn_qq.continuousAt ho)
  have c2 : ContinuousAt (fun F => W R F + 4) F0 :=
    ((continuous_W hR hR').add continuous_const).continuousAt
  have hev : ∀ᶠ F in 𝓝 F0, 0 < det F ∧ NN R F = W R F + 4 := by
    filter_upwards [ho, c1.eventually_lt c2 hq] with F h1 h2
    exact ⟨h1, max_eq_left h2.le⟩
  exact exists_entries hev

lemma norm_fderiv_le_entries {φ : E3 → E3} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E3)
    (h : ∀ i j, |grad φ x i j| ≤ ρ) : ‖fderiv ℝ φ x‖ ≤ 3 * ρ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [← lin_grad, lin_apply, Real.norm_eq_abs]
  simp only [mulVec, dotProduct, Fin.sum_univ_three]
  have b : ∀ j, |grad φ x i j * y j| ≤ ρ * ‖y‖ := fun j => by
    rw [abs_mul]
    exact mul_le_mul (h i j) (norm_le_pi_norm y j) (abs_nonneg _) hρ
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith [b 0, b 1, b 2]

/-- A small perturbation of `F₀ x` is a smooth diffeomorphism of `ℝ³`. -/
theorem diffeo_F0 {φ : E3 → E3} (cφ : ContDiff ℝ (⊤ : ℕ∞) φ) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 6) (h : ∀ x i j, |grad φ x i j| ≤ ρ) (hd : ∀ x, 0 < det (F0 + grad φ x)) :
    ∃ w : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) w ∧ (∀ x, w (F0 *ᵥ x + φ x) = x) ∧
      ∀ y, F0 *ᵥ w y + φ (w y) = y := by
  let J : M3 := diagonal ![1, 1 / 2, 1 / 3]
  have hJ : J * F0 = 1 := by
    rw [F0, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; fin_cases i <;> norm_num
  have hJ' : F0 * J = 1 := mul_eq_one_comm.1 hJ
  have hJn : ∀ v : E3, ‖J *ᵥ v‖ ≤ ‖v‖ := by
    intro v
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have hv := norm_le_pi_norm v i
    rw [mulVec_diagonal, norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) hv
    fin_cases i <;> norm_num
  let g : E3 → E3 := fun x => x + lin J (φ x)
  have cg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_id.add ((lin J).contDiff.comp cφ)
  have dφ : Differentiable ℝ φ := cφ.differentiable (by simp)
  have hlip : ∀ x y, ‖φ x - φ y‖ ≤ 3 * ρ * ‖x - y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => dφ z)
      (fun z _ => norm_fderiv_le_entries h0 z (h z)) (mem_univ y) (mem_univ x)
  have hgrad : ∀ x, grad g x = J * (F0 + grad φ x) := by
    intro x
    refine grad_of_hasFDerivAt ?_
    have h1 := (hasFDerivAt_id x).add ((lin J).hasFDerivAt.comp x (dφ x).hasFDerivAt)
    refine h1.congr_fderiv ?_
    rw [Matrix.mul_add, hJ, ← lin_grad, lin_comp, ← sub_eq_zero]
    ext y i
    simp [add_mulVec]
  obtain ⟨k, ck, k1, k2⟩ := diffeo_of_near_id cg (fun x y => by
      have e : g x - g y - (x - y) = J *ᵥ (φ x - φ y) := by
        simp only [g, lin_apply, mulVec_sub]; abel
      rw [e]
      refine ((hJn _).trans (hlip x y)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (fun x => by
      rw [hgrad, det_mul]
      refine mul_ne_zero ?_ (hd x).ne'
      simp [J, Fin.prod_univ_three])
  have hu : ∀ x, F0 *ᵥ x + φ x = F0 *ᵥ g x := by
    intro x
    simp only [g, lin_apply, mulVec_add, mulVec_mulVec, hJ', one_mulVec]
  refine ⟨fun y => k (lin J y), ck.comp (lin J).contDiff, fun x => ?_, fun y => ?_⟩
  · change k (J *ᵥ (F0 *ᵥ x + φ x)) = x
    rw [hu, mulVec_mulVec, hJ, one_mulVec, k1]
  · change F0 *ᵥ k (J *ᵥ y) + φ (k (J *ᵥ y)) = y
    rw [hu, k2, mulVec_mulVec, hJ', one_mulVec]

theorem NN_competitor {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ, TestField φ ∧ (∀ x, √(∑ i, ∑ j, grad φ x i j ^ 2) < ρ) ∧ (∀ x, 0 < det (F0 + grad φ x)) ∧
      (∃ w : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) w ∧ (∀ x, w (F0 *ᵥ x + φ x) = x) ∧
        ∀ y, F0 *ᵥ w y + φ (w y) = y) ∧
      IntegrableOn (fun x => NN R (F0 + grad φ x)) cube ∧
      ∫ x in cube, NN R (F0 + grad φ x) < NN R F0 := by
  obtain ⟨η, hη, hN⟩ := NN_near_F0 hR hR'
  obtain ⟨φ, hT, he, hint, hlt⟩ := W_competitor hR hR'
    (show 0 < min η (min (ρ / 3) (1 / 6)) by positivity)
  have e1 : ∀ x i j, |grad φ x i j| < η := fun x i j => (he x i j).trans_le (min_le_left _ _)
  have e2 : ∀ x i j, |grad φ x i j| < ρ / 3 := fun x i j =>
    (he x i j).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ∀ x i j, |grad φ x i j| ≤ 1 / 6 := fun x i j =>
    ((he x i j).trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hN' : ∀ x, NN R (F0 + grad φ x) = W R (F0 + grad φ x) + 4 := fun x => (hN _ (e1 x)).2
  have h0 : NN R F0 = W R F0 + 4 := by
    have := (hN 0 (fun i j => by simpa using hη)).2
    simpa using this
  have hd : ∀ x, 0 < det (F0 + grad φ x) := fun x => (hN _ (e1 x)).1
  have i4 : IntegrableOn (fun _ : E3 => (4 : ℝ)) cube := continuous_const.integrableOn_Icc
  refine ⟨φ, hT, fun x => ?_, hd, diffeo_F0 hT.1 (by norm_num) le_rfl e3 hd, ?_, ?_⟩
  · rw [Real.sqrt_lt' hρ]
    have s : ∀ i j, grad φ x i j ^ 2 < (ρ / 3) ^ 2 := fun i j => by
      rw [← sq_abs]; exact pow_lt_pow_left₀ (e2 x i j) (abs_nonneg _) two_ne_zero
    simp only [Fin.sum_univ_three]
    linarith [s 0 0, s 0 1, s 0 2, s 1 0, s 1 1, s 1 2, s 2 0, s 2 1, s 2 2]
  · simp only [hN']; exact hint.add i4
  · simp only [hN', h0]
    rw [integral_add hint i4, setIntegral_const, measureReal_def, volume_cube]
    simp; exact hlt

/-- A bijective perturbation supported in the cube maps the closed cube onto `F₀` of it. -/
lemma image_cube {φ w : E3 → E3} (hs : tsupport φ ⊆ {x | ∀ i, 0 < x i ∧ x i < 1})
    (h1 : ∀ x, w (F0 *ᵥ x + φ x) = x) (h2 : ∀ y, F0 *ᵥ w y + φ (w y) = y) :
    (fun x => F0 *ᵥ x + φ x) '' cube = (fun x => F0 *ᵥ x) '' cube := by
  have hz : ∀ x, x ∉ cube → φ x = 0 := by
    intro x hx
    by_contra h
    exact hx ⟨fun i => (hs (subset_tsupport _ h) i).1.le, fun i => (hs (subset_tsupport _ h) i).2.le⟩
  let J : M3 := diagonal ![1, 1 / 2, 1 / 3]
  have hJ : J * F0 = 1 := by
    rw [F0, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; fin_cases i <;> norm_num
  have hJ' : F0 * J = 1 := mul_eq_one_comm.1 hJ
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨J *ᵥ (F0 *ᵥ x + φ x), ?_, by simp only [mulVec_mulVec, hJ', one_mulVec]⟩
    by_contra hn
    have e : F0 *ᵥ (J *ᵥ (F0 *ᵥ x + φ x)) + φ (J *ᵥ (F0 *ᵥ x + φ x)) = F0 *ᵥ x + φ x := by
      rw [hz _ hn, add_zero, mulVec_mulVec, hJ', one_mulVec]
    have := congrArg w e
    rw [h1, h1] at this
    exact hn (by rw [this]; exact hx)
  · rintro ⟨z, hx, rfl⟩
    refine ⟨w (F0 *ᵥ z), ?_, h2 _⟩
    by_contra hn
    have e := h2 (F0 *ᵥ z)
    rw [hz _ hn, add_zero] at e
    have := congrArg (fun v => J *ᵥ v) e
    simp only [mulVec_mulVec, hJ, one_mulVec] at this
    exact hn (by rw [this]; exact hx)

/-- Statement (i). -/
theorem compressible_posdet :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ → ℝ, ContinuousOn N {F | 0 < det F} ∧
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
          + Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i) < N (diagonal ![1, 2, 3]) := by
  obtain ⟨R, h0, h1, hconv⟩ := W_rankOne_convex
  refine ⟨NN R, ?_, fun F => NN_nonneg R, fun Q₁ Q₂ F a b c d _ => ?_,
    NN_convex (hconv R h0 le_rfl), fun F => NN_eq_zero_iff h0 h1, NN_det R, NN_growth R,
    fun ρ hρ => ?_⟩
  · exact ((continuous_W h0 h1).add continuous_const).continuousOn.sup
      (continuousOn_const.mul continuousOn_qq)
  · simp only [NN, qq, W_iso R (show Q₁ ∈ SO from ⟨a, b⟩) (show Q₂ ∈ SO from ⟨c, d⟩),
      frobSq_iso (show Q₁ ∈ SO from ⟨a, b⟩) (show Q₂ ∈ SO from ⟨c, d⟩), det_mul, b, d, one_mul,
      mul_one]
  · obtain ⟨φ, ⟨c1, c2, c3⟩, g1, g2, ⟨w, cw, w1, w2⟩, g3⟩ := NN_competitor h0 h1 hρ
    exact ⟨φ, c1, c2, c3, g1, g2, ⟨w, cw, w1, w2⟩, image_cube c3 w1 w2, g3⟩

end Morrey
