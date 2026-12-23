import Mathlib
import Morrey.Energy

/-! # Pointwise energy bound by a constant below `20` plus a mean-zero oscillation -/

open Matrix MeasureTheory

namespace Morrey

/-- Rescaled Fourier modes have zero average. -/
theorem mode_avg_scaled (ε : ℝ) (m n : ℤ) (θ : ℝ) (h : m ≠ 0 ∨ n ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    ∫ x in cube, Real.cos (m * pX ε ((k : ℝ) • x) + n * pY ((k : ℝ) • x) + θ) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hper : Per fun x => Real.cos (m * pX ε ((k : ℝ) • x) + n * pY ((k : ℝ) • x) + θ) := by
    intro x z
    have : (k : ℝ) • (x + fun i => (z i : ℝ))
        = (k : ℝ) • x + fun i => (((k : ℤ) * z i : ℤ) : ℝ) := by
      ext i; simp [mul_add]
    simp only [this]
    exact mode_per ε m n θ ((k : ℝ) • x) (fun i => (k : ℤ) * z i)
  have shift : ∀ t : Fin 3 → ℝ, (∀ y, Real.cos (m * pX ε (y + t) + n * pY (y + t) + θ)
      = -Real.cos (m * pX ε y + n * pY y + θ)) →
      ∫ x in cube, Real.cos (m * pX ε ((k : ℝ) • x) + n * pY ((k : ℝ) • x) + θ) = 0 := by
    intro t ht
    refine integral_cube_eq_zero hper ((k : ℝ)⁻¹ • t) fun x => ?_
    rw [smul_add, smul_smul, mul_inv_cancel₀ hk', one_smul]
    exact ht _
  by_cases hm : m = 0
  · subst hm
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.resolve_left (by simp)
    refine shift ![0, 0, 1 / (8 * n)] fun x => ?_
    rw [← Real.cos_add_pi]
    congr 1
    simp [pY]; field_simp; ring
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    refine shift ![1 / (2 * m), 0, 0] fun x => ?_
    rw [← Real.cos_add_pi]
    congr 1
    simp [pX, pY]; field_simp; ring

lemma continuous_TP_scaled (ε : ℝ) (k : ℕ) (l) :
    Continuous fun x : Fin 3 → ℝ => TP l (pX ε ((k : ℝ) • x)) (pY ((k : ℝ) • x)) :=
  (continuous_TP ε l).comp (continuous_const_smul (k : ℝ))

theorem avg_TP_scaled (ε : ℝ) {k : ℕ} (hk : k ≠ 0) : ∀ l, TPok l →
    ∫ x in cube, TP l (pX ε ((k : ℝ) • x)) (pY ((k : ℝ) • x)) = 0
  | [], _ => by simp [TP]
  | (α, β, m, n) :: l, h => by
    have h1 : Continuous fun x : Fin 3 → ℝ => pX ε ((k : ℝ) • x) :=
      (continuous_phases ε).1.comp (continuous_const_smul _)
    have h2 : Continuous fun x : Fin 3 → ℝ => pY ((k : ℝ) • x) :=
      (continuous_phases ε).2.comp (continuous_const_smul _)
    have ih := avg_TP_scaled ε hk l h.2
    have hcos := mode_avg_scaled ε m n 0 h.1 hk
    have hsin := mode_avg_scaled ε m n (-(Real.pi / 2)) h.1 hk
    simp only [add_zero] at hcos
    simp only [← sub_eq_add_neg, Real.cos_sub_pi_div_two] at hsin
    have i1 : IntegrableOn (fun x : Fin 3 → ℝ =>
        α * Real.cos ((m : ℝ) * pX ε ((k : ℝ) • x) + (n : ℝ) * pY ((k : ℝ) • x))) cube :=
      (show Continuous _ by fun_prop).integrableOn_Icc
    have i2 : IntegrableOn (fun x : Fin 3 → ℝ =>
        β * Real.sin ((m : ℝ) * pX ε ((k : ℝ) • x) + (n : ℝ) * pY ((k : ℝ) • x))) cube :=
      (show Continuous _ by fun_prop).integrableOn_Icc
    have i12 : IntegrableOn (fun x : Fin 3 → ℝ =>
        α * Real.cos ((m : ℝ) * pX ε ((k : ℝ) • x) + (n : ℝ) * pY ((k : ℝ) • x))
        + β * Real.sin ((m : ℝ) * pX ε ((k : ℝ) • x) + (n : ℝ) * pY ((k : ℝ) • x))) cube :=
      i1.add i2
    simp only [TP]
    rw [integral_add i12 (continuous_TP_scaled ε k l).integrableOn_Icc, ih, integral_add i1 i2,
      integral_const_mul, integral_const_mul, hcos, hsin]
    simp

/-- For a fixed amplitude `ε`, the energy of the periodic map is pointwise at most a constant
`c < 20` plus a continuous function whose average vanishes after every integer rescaling. -/
theorem energy_bound {r : ℝ} (hr : 0 < r) : ∃ (ε c : ℝ) (T : (Fin 3 → ℝ) → ℝ), c < 20 ∧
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
  have t := fun L => continuous_TP ε L
  refine ⟨ε, 20 - 1539156199 / 22195200 * ε ^ 4 + D * ε ^ 5,
    fun x => (ε * TP L1 (pX ε x) (pY x) + ε ^ 2 * TP L2 (pX ε x) (pY x)
      + ε ^ 3 * TP L3 (pX ε x) (pY x)) + ε ^ 4 * TP L4 (pX ε x) (pY x), ?_, ?_, ?_, ?_⟩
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

end Morrey
