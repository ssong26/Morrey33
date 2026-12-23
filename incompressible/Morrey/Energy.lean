import Mathlib
import Morrey.Fourier
import Morrey.Natural

/-! # The periodic perturbation lowers the energy -/

open Matrix MeasureTheory

namespace Morrey

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

lemma abs_sin_sub_self (d : ℝ) : |Real.sin d - d| ≤ 2 * d ^ 2 := by
  rcases le_total |d| 1 with h | h
  · have h1 := Real.sin_bound h
    have h0 := abs_nonneg d
    have e2 : |d| ^ 2 = d ^ 2 := sq_abs d
    have h3 : |d ^ 3 / 6| ≤ d ^ 2 / 6 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6), ← e2]
      have : |d| ^ 3 ≤ |d| ^ 2 := pow_le_pow_of_le_one h0 h (by norm_num)
      linarith
    have h4 : |d| ^ 5 ≤ d ^ 2 := by
      rw [← e2]; exact pow_le_pow_of_le_one h0 h (by norm_num)
    have h5 := sq_nonneg d
    have a := abs_le.1 h1
    have b := abs_le.1 h3
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have h1 := Real.abs_sin_le_one d
    have h2 : |d| ≤ d ^ 2 := by rw [← sq_abs d]; nlinarith
    have h3 : |Real.sin d - d| ≤ |Real.sin d| + |d| := abs_sub _ _
    linarith

lemma cos_shift_bound (X d : ℝ) :
    |Real.cos (X - d) - Real.cos X - d * Real.sin X| ≤ 3 * d ^ 2 := by
  have e : Real.cos (X - d) - Real.cos X - d * Real.sin X
      = Real.cos X * (Real.cos d - 1) + Real.sin X * (Real.sin d - d) := by
    rw [Real.cos_sub]; ring
  have h1 : |Real.cos d - 1| ≤ d ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.one_sub_sq_div_two_le_cos (x := d), Real.cos_le_one d, sq_nonneg d]
  have h2 : |Real.cos X * (Real.cos d - 1)| ≤ d ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one X)).trans h1
  have h3 : |Real.sin X * (Real.sin d - d)| ≤ 2 * d ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one X)).trans (abs_sin_sub_self d)
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

lemma bd_fa : Bd fun _ => fa := ⟨1, fun _ _ _ => Real.abs_cos_le_one _⟩
lemma bd_fq : Bd fun _ => fq := ⟨1, fun _ _ _ => Real.abs_cos_le_one _⟩
lemma bd_ft : Bd fun _ => ft := ⟨1, fun _ _ _ => Real.abs_cos_le_one _⟩
lemma bd_fb : Bd fun _ => fb := by
  refine ⟨152, fun _ w _ => ?_⟩
  have h : |Real.sin (w.1 - w.2) * Real.sin w.1| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have h' := abs_le.1 h
  simp only [fb]
  rw [abs_le]; constructor <;> linarith [h'.1, h'.2]

theorem jet_a1 : JE a1 (fun _ => 0) fa (fun _ => 0) fb (fun _ => 0) := by
  refine ⟨Bd.const 0, bd_fa, Bd.const 0, bd_fb, Bd.const 0,
    fun ε w => (Real.cos (w.1 - 152 * ε ^ 2 * Real.sin (w.1 - w.2)) - Real.cos w.1
      - 152 * ε ^ 2 * Real.sin (w.1 - w.2) * Real.sin w.1) / ε ^ 4, ⟨3 * 152 ^ 2, ?_⟩, ?_⟩
  · intro ε w _
    have h := cos_shift_bound w.1 (152 * ε ^ 2 * Real.sin (w.1 - w.2))
    have hs : Real.sin (w.1 - w.2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have h4 : 0 ≤ ε ^ 4 := by positivity
    rw [abs_div, abs_of_nonneg h4]
    refine div_le_of_le_mul₀ h4 (by norm_num) (h.trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hs h4]
  · intro ε w
    by_cases hε : ε = 0
    · subst hε; simp [a1]
    · simp only [a1, fa, fb]; field_simp; ring

theorem jet_a4 : JE a4 (fun _ => 0) (fun _ => 0) fq (fun _ => 0) (fun _ => 0) :=
  ⟨Bd.const 0, Bd.const 0, bd_fq, Bd.const 0, Bd.const 0, fun _ _ => 0, Bd.const 0,
    fun ε w => by simp only [a4, fq]; ring⟩

theorem jet_a2 : JE a2 (fun _ => 0) ft (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  ⟨Bd.const 0, bd_ft, Bd.const 0, Bd.const 0, Bd.const 0, fun _ _ => 0, Bd.const 0,
    fun ε w => by simp only [a2, ft]; ring⟩

/-- Expansion of `G` along the perturbation, in Fourier form. -/
theorem jet_energy : JE (fun ε w => G (uP (a1 ε w) (a4 ε w) (a2 ε w)) (vP (a1 ε w) (a4 ε w) (a2 ε w)))
    (fun _ => 0) (fun w => TP L1 w.1 w.2) (fun w => TP L2 w.1 w.2) (fun w => TP L3 w.1 w.2)
    (fun w => -(1539156199 / 22195200) + TP L4 w.1 w.2) := by
  have h := jet_G (jet_uP jet_a1 jet_a4 jet_a2) (jet_vP jet_a1 jet_a4 jet_a2)
  refine h.congr (fun _ _ => rfl) (fun _ => rfl) (fun w => ?_) (fun w => ?_) (fun w => ?_)
    (fun w => ?_)
  · have := fourier1 w; linear_combination this
  · have := fourier2 w; linear_combination this
  · have := fourier3 w; linear_combination this
  · have := fourier4 w; linear_combination this

theorem N_F0 {r : ℝ} (hr : 0 < r) : N r F0 = 20 := by
  have e : F0 = gradU 0 0 0 := by simp [gradU]
  have m : frobSq F0 = 273 / 16 := by rw [e, frobSq_gradU]; norm_num
  have hu : uF F0 = 0 := by rw [e, uF_gradU]; simp [uP]
  have hv : vF F0 = 0 := by rw [e, vF_gradU]; simp [vP]
  have hG : G 0 0 = 0 := by simp [G]
  have hP : P r 0 0 = -(r / 8) := by simp [P]
  rw [N, hu, hv, m, W_eq_max (by simpa using hr) (by simpa using hr), hG, hP,
    show max 0 (-(r / 8)) = 0 from max_eq_left (by linarith)]
  norm_num

/-- Item 3: the periodic perturbation has strictly smaller energy. -/
theorem energy_lt {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) : ∃ ε : ℝ,
    IntegrableOn (fun x => N r (F0 + grad (φ ε) x)) cube ∧
    ∫ x in cube, N r (F0 + grad (φ ε) x) < N r F0 := by
  have ju := jet_uP jet_a1 jet_a4 jet_a2
  have jv := jet_vP jet_a1 jet_a4 jet_a2
  obtain ⟨A, hA, bA⟩ := ju.small
  obtain ⟨B, hB, bB⟩ := jv.small
  obtain ⟨C, hC, bC⟩ := jet_energy.small
  obtain ⟨D, hD, bD⟩ := jet_energy.remainder
  let K := 33 * A + 15 * B + C + D + 1
  have hK : 0 < K := by positivity
  let ε := min 1 (min (r / 8) 1 / K)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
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
  -- continuity and integration
  have hcX := (continuous_phases ε).1
  have hcY := (continuous_phases ε).2
  have hcont : Continuous fun x => N r (F0 + grad (φ ε) x) := by
    have hg : Continuous (grad (φ ε)) := by
      have h1 : Continuous (fderiv ℝ (φ ε)) := (contDiff_φ ε).continuous_fderiv (by simp)
      refine continuous_matrix fun i j => ?_
      exact (continuous_apply i).comp (h1.clm_apply continuous_const)
    exact (continuous_N hr hr').comp (continuous_const.add hg)
  refine ⟨ε, hcont.integrableOn_Icc, ?_⟩
  rw [N_F0 hr]
  let T : (Fin 3 → ℝ) → ℝ := fun x => (ε * TP L1 (pX ε x) (pY x) + ε ^ 2 * TP L2 (pX ε x) (pY x)
    + ε ^ 3 * TP L3 (pX ε x) (pY x)) + ε ^ 4 * TP L4 (pX ε x) (pY x)
  have t1 := continuous_TP ε L1
  have t2 := continuous_TP ε L2
  have t3 := continuous_TP ε L3
  have t4 := continuous_TP ε L4
  have i1 : IntegrableOn (fun x => ε * TP L1 (pX ε x) (pY x)) cube :=
    (continuous_const.mul t1).integrableOn_Icc
  have i2 : IntegrableOn (fun x => ε ^ 2 * TP L2 (pX ε x) (pY x)) cube :=
    (continuous_const.mul t2).integrableOn_Icc
  have i3 : IntegrableOn (fun x => ε ^ 3 * TP L3 (pX ε x) (pY x)) cube :=
    (continuous_const.mul t3).integrableOn_Icc
  have i4 : IntegrableOn (fun x => ε ^ 4 * TP L4 (pX ε x) (pY x)) cube :=
    (continuous_const.mul t4).integrableOn_Icc
  have i12 : IntegrableOn (fun x => ε * TP L1 (pX ε x) (pY x) + ε ^ 2 * TP L2 (pX ε x) (pY x))
    cube := i1.add i2
  have i123 : IntegrableOn (fun x => ε * TP L1 (pX ε x) (pY x) + ε ^ 2 * TP L2 (pX ε x) (pY x)
    + ε ^ 3 * TP L3 (pX ε x) (pY x)) cube := i12.add i3
  have iT : IntegrableOn T cube := i123.add i4
  have hT : ∫ x in cube, T x = 0 := by
    simp only [T]
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, avg_TP ε _ L1_ok,
      avg_TP ε _ L2_ok, avg_TP ε _ L3_ok, avg_TP ε _ L4_ok]
    simp
  let c : ℝ := 20 - 1539156199 / 22195200 * ε ^ 4 + D * ε ^ 5
  have ic : IntegrableOn (fun _ : Fin 3 → ℝ => c) cube := continuous_const.integrableOn_Icc
  have hle : ∫ x in cube, N r (F0 + grad (φ ε) x) ≤ ∫ x in cube, (c + T x) := by
    refine setIntegral_mono hcont.integrableOn_Icc (ic.add iT) fun x => ?_
    have := key (pX ε x, pY x)
    dsimp only
    rw [grad_φ]
    refine this.trans_eq ?_
    simp only [c, T]; ring
  have hc : ∫ x in cube, (c + T x) = c := by
    rw [integral_add ic iT, hT, setIntegral_const, measureReal_def, volume_cube]; simp
  rw [hc] at hle
  refine hle.trans_lt ?_
  have e4 : 0 < ε ^ 4 := by positivity
  have : D * ε ≤ 1 := by linarith
  have h5 : D * ε ^ 5 ≤ ε ^ 4 := by nlinarith
  simp only [c]; linarith

end Morrey
