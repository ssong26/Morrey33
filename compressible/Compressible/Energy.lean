import Mathlib
import Compressible.ExpR1
import Compressible.ExpR2
import Compressible.ExpR3
import Compressible.ExpH
import Compressible.Density
import Compressible.Cutoff

/-! # The energy of the periodic field, and the main statement -/

open Matrix MeasureTheory Set Filter Topology

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

lemma ord_F0 : Ord ![1, 2, 3] := by norm_num [Ord]

lemma lam_F0 : lam F0 = ![1, 2, 3] := lam_diagonal ord_F0

lemma dd_F0 : dd1 F0 = 0 ∧ dd2 F0 = 0 ∧ dd3 F0 = 0 := by
  simp [dd1, dd2, dd3, lam_F0]

/-- The entries of the perturbation are `O(ε)`. -/
lemma entries_small : ∃ C, 0 ≤ C ∧ ∀ ε w, |ε| ≤ 1 → ∀ i j, |GF ε w i j| ≤ C * |ε| := by
  have key : ∀ i j, ∃ C, 0 ≤ C ∧ ∀ ε w, |ε| ≤ 1 → |GF ε w i j| ≤ C * |ε| := by
    intro i j
    have h : ∀ {f : ℝ → ℝ × ℝ → ℝ} {c : ℝ} {f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ},
        JE f (fun _ => c) f₁ f₂ f₃ f₄ → (∀ ε w, f ε w = c + GF ε w i j) →
        ∃ C, 0 ≤ C ∧ ∀ ε w, |ε| ≤ 1 → |GF ε w i j| ≤ C * |ε| := by
      intro f c f₁ f₂ f₃ f₄ hf he
      exact ((hf.add (JE.const (-c))).congr (g := fun ε w => GF ε w i j) (g₀ := fun _ => 0)
        (fun ε w => by rw [he]; ring) (fun _ => by ring) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl)).small
    fin_cases i <;> fin_cases j
    · exact h je_F00 fun ε w => by simp [FF, F0]
    · exact h je_F01 fun ε w => by simp [FF, F0]
    · exact h je_F02 fun ε w => by simp [FF, F0]
    · exact h je_F10 fun ε w => by simp [FF, F0]
    · exact h je_F11 fun ε w => by simp [FF, F0]
    · exact h je_F12 fun ε w => by simp [FF, F0]
    · exact h je_F20 fun ε w => by simp [FF, F0]
    · exact h je_F21 fun ε w => by simp [FF, F0]
    · exact h je_F22 fun ε w => by simp [FF, F0]
  choose C hC hb using key
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j,
    fun ε w hε i j => (hb i j ε w hε).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
  exact (Finset.single_le_sum (f := fun j => C i j) (fun j _ => hC i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, C i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ i))

lemma lam_small : ∃ C, 0 ≤ C ∧ ∀ ε w, |ε| ≤ 1 →
    |lam (FF ε w) 0 - 1| ≤ C * |ε| ∧ |lam (FF ε w) 1 - 2| ≤ C * |ε| ∧
    |lam (FF ε w) 2 - 3| ≤ C * |ε| := by
  obtain ⟨C, hC, hb⟩ := entries_small
  refine ⟨45 * C, by positivity, fun ε w hε => ?_⟩
  have hn : n1 (FF ε w - F0) ≤ 9 * (C * |ε|) := by
    rw [FF, add_sub_cancel_left, n1]
    have := hb ε w hε
    simp only [Fin.sum_univ_three]
    linarith [this 0 0, this 0 1, this 0 2, this 1 0, this 1 1, this 1 2, this 2 0, this 2 1,
      this 2 2]
  have h := fun i => (lam_lip i (FF ε w) F0).trans
    ((mul_le_mul_of_nonneg_left hn (by norm_num)).trans_eq (by ring : _ = 45 * C * |ε|))
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [lam_F0] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- A true root close to an approximate root. -/
lemma root_close {x a b c p : ℝ} {i : ℝ} (hi : 1 ≤ i) (hx : |x - i| ≤ 1 / 10) (ha : |a - i| ≤ 1 / 10)
    (hb : |b - i| ≥ 9 / 10 ∧ 1 / 2 ≤ b) (hc : |c - i| ≥ 9 / 10 ∧ 1 / 2 ≤ c)
    (h : |(x ^ 2 - a ^ 2) * (x ^ 2 - b ^ 2) * (x ^ 2 - c ^ 2)| ≤ p) : |x - a| ≤ p := by
  have hx' := abs_le.1 hx
  have ha' := abs_le.1 ha
  have far : ∀ {t : ℝ}, |t - i| ≥ 9 / 10 ∧ 1 / 2 ≤ t → 1 ≤ |x ^ 2 - t ^ 2| := by
    intro t ⟨h1, h2⟩
    have e : x ^ 2 - t ^ 2 = (x - t) * (x + t) := by ring
    have h3 : 8 / 10 ≤ |x - t| := by
      have := abs_sub_abs_le_abs_sub (t - i) (x - i)
      rw [show t - i - (x - i) = -(x - t) by ring, abs_neg] at this
      linarith
    have h4 : 14 / 10 ≤ x + t := by linarith [hx'.1]
    rw [e, abs_mul, abs_of_pos (show 0 < x + t by linarith)]
    nlinarith
  have fb := far hb
  have fc := far hc
  have fa : |x - a| ≤ |x ^ 2 - a ^ 2| := by
    rw [show x ^ 2 - a ^ 2 = (x - a) * (x + a) by ring, abs_mul,
      abs_of_pos (show 0 < x + a by linarith [hx'.1, ha'.1])]
    nlinarith [abs_nonneg (x - a), hx'.1, ha'.1]
  rw [abs_mul, abs_mul] at h
  have h1 : |x ^ 2 - a ^ 2| ≤ |x ^ 2 - a ^ 2| * |x ^ 2 - b ^ 2| :=
    le_mul_of_one_le_right (abs_nonneg _) fb
  have h2 : |x ^ 2 - a ^ 2| * |x ^ 2 - b ^ 2|
      ≤ |x ^ 2 - a ^ 2| * |x ^ 2 - b ^ 2| * |x ^ 2 - c ^ 2| :=
    le_mul_of_one_le_right (by positivity) fc
  linarith

/-- The explicit polynomials approximate the signed singular values up to `O(ε⁵)`. -/
theorem lam_approx : ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε w, |ε| ≤ ε₀ →
    |X0 ε w - lam (FF ε w) 0| ≤ C * |ε| ^ 5 ∧ |X1 ε w - lam (FF ε w) 1| ≤ C * |ε| ^ 5 ∧
    |X2 ε w - lam (FF ε w) 2| ≤ C * |ε| ^ 5 := by
  obtain ⟨A, hA, bA⟩ := lam_small
  obtain ⟨B0, hB0, b0⟩ := je_d01.small
  obtain ⟨B1, hB1, b1⟩ := je_d11.small
  obtain ⟨B2, hB2, b2⟩ := je_d21.small
  obtain ⟨R0, hR0, r0⟩ := je_res0.remainder
  obtain ⟨R1, hR1, r1⟩ := je_res1.remainder
  obtain ⟨R2, hR2, r2⟩ := je_res2.remainder
  let S := A + B0 + B1 + B2 + 1
  have hS : 0 < S := by positivity
  refine ⟨R0 + R1 + R2, min 1 (1 / (10 * S)), by positivity, by positivity, min_le_left _ _,
    fun ε w hε => ?_⟩
  have h1 : |ε| ≤ 1 := hε.trans (min_le_left _ _)
  have h2 : S * |ε| ≤ 1 / 10 := by
    have := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have e0 := abs_nonneg ε
  have hSe : S * |ε| = A * |ε| + B0 * |ε| + B1 * |ε| + B2 * |ε| + |ε| := by simp only [S]; ring
  have nA := mul_nonneg hA e0; have n0 := mul_nonneg hB0 e0
  have n1 := mul_nonneg hB1 e0; have n2 := mul_nonneg hB2 e0
  obtain ⟨a0, a1, a2⟩ := bA ε w h1
  have x0 : |X0 ε w - 1| ≤ 1 / 10 := (b0 ε w h1).trans (by linarith)
  have x1 : |X1 ε w - 2| ≤ 1 / 10 := (b1 ε w h1).trans (by linarith)
  have x2 : |X2 ε w - 3| ≤ 1 / 10 := (b2 ε w h1).trans (by linarith)
  have l0 : |lam (FF ε w) 0 - 1| ≤ 1 / 10 := a0.trans (by linarith)
  have l1 : |lam (FF ε w) 1 - 2| ≤ 1 / 10 := a1.trans (by linarith)
  have l2 : |lam (FF ε w) 2 - 3| ≤ 1 / 10 := a2.trans (by linarith)
  have p5 : 0 ≤ |ε| ^ 5 := by positivity
  have q0 := mul_nonneg hR0 p5; have q1 := mul_nonneg hR1 p5; have q2 := mul_nonneg hR2 p5
  have hchi := lam_chi (FF ε w)
  have k0 := r0 ε w h1
  have k1 := r1 ε w h1
  have k2 := r2 ε w h1
  simp only [mul_zero, add_zero, sub_zero, hchi] at k0 k1 k2
  generalize lam (FF ε w) 0 = m0 at *
  generalize lam (FF ε w) 1 = m1 at *
  generalize lam (FF ε w) 2 = m2 at *
  have l0' := abs_le.1 l0; have l1' := abs_le.1 l1; have l2' := abs_le.1 l2
  have up : ∀ {t : ℝ}, 9 / 10 ≤ t → |t| ≥ 9 / 10 := fun h => h.trans (le_abs_self _)
  have dn : ∀ {t : ℝ}, t ≤ -(9 / 10) → |t| ≥ 9 / 10 := fun {t} h => by
    have := neg_le_abs t; linarith
  refine ⟨?_, ?_, ?_⟩
  · refine (root_close (i := 1) le_rfl x0 l0 ⟨up (by linarith), by linarith⟩
      ⟨up (by linarith), by linarith⟩ k0).trans (by linarith)
  · refine (root_close (i := 2) (by norm_num) x1 l1 (b := m0) (c := m2)
      ⟨dn (by linarith), by linarith⟩ ⟨up (by linarith), by linarith⟩
      (le_trans (le_of_eq (by congr 1; ring)) k1)).trans (by linarith)
  · refine (root_close (i := 3) (by norm_num) x2 l2 (b := m0) (c := m1)
      ⟨dn (by linarith), by linarith⟩ ⟨dn (by linarith), by linarith⟩
      (le_trans (le_of_eq (by congr 1; ring)) k2)).trans (by linarith)

/-- `h` is Lipschitz near the origin. -/
lemma h_lip : ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧ ∀ x y z x' y' z' s : ℝ, |x| < r → |y| < r → |z| < r →
    |x'| < r → |y'| < r → |z'| < r → |x - x'| ≤ s → |y - y'| ≤ s → |z - z'| ≤ s →
    |h x y z - h x' y' z'| ≤ L * s := by
  have hc : ContDiff ℝ 1 fun w : ℝ × ℝ × ℝ => h w.1 w.2.1 w.2.2 := by
    unfold h; fun_prop
  obtain ⟨L, t, ht, hL⟩ := hc.contDiffAt.exists_lipschitzOnWith (x := 0)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨L, r, L.2, hr, fun x y z x' y' z' s h1 h2 h3 h1' h2' h3' d1 d2 d3 => ?_⟩
  have mem : ∀ {a b c : ℝ}, |a| < r → |b| < r → |c| < r → (a, b, c) ∈ t := by
    intro a b c ha hb hc
    apply hsub
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_lt ha (max_lt hb hc)
  have := hL.dist_le_mul _ (mem h1 h2 h3) _ (mem h1' h2' h3')
  rw [Real.dist_eq] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ L.2)
  rw [dist_eq_norm, Prod.norm_def, Prod.norm_def]
  exact max_le d1 (max_le d2 d3)

/-- The mean-zero oscillation of the energy. -/
noncomputable def osc (a b c d : List (ℝ × ℤ × ℤ)) (ε : ℝ) (x : E3) : ℝ :=
  (ε * TP a (pX x) (pY x) + ε ^ 2 * TP b (pX x) (pY x))
    + (ε ^ 3 * TP c (pX x) (pY x) + ε ^ 4 * TP d (pX x) (pY x))

lemma continuous_osc (a b c d) (ε : ℝ) : Continuous (osc a b c d ε) :=
  ((continuous_const.mul (continuous_TP a)).add (continuous_const.mul (continuous_TP b))).add
    ((continuous_const.mul (continuous_TP c)).add (continuous_const.mul (continuous_TP d)))

lemma avg_osc {a b c d} (ha : TPok a) (hb : TPok b) (hc : TPok c) (hd : TPok d) (ε : ℝ) {k : ℕ}
    (hk : k ≠ 0) : ∫ x in cube, osc a b c d ε ((k : ℝ) • x) = 0 := by
  let f : ℝ → List (ℝ × ℤ × ℤ) → E3 → ℝ := fun s L x =>
    s * TP L (pX ((k : ℝ) • x)) (pY ((k : ℝ) • x))
  have i : ∀ s L, IntegrableOn (f s L) cube := fun s L =>
    (continuous_const.mul ((continuous_TP L).comp (continuous_const_smul (k : ℝ)))).integrableOn_Icc
  have z : ∀ s {L}, TPok L → ∫ x in cube, f s L x = 0 := fun s L hL => by
    simp only [f]; rw [integral_const_mul, avg_TP hk L hL, mul_zero]
  have i12 : IntegrableOn (fun x => f ε a x + f (ε ^ 2) b x) cube := (i _ _).add (i _ _)
  have i34 : IntegrableOn (fun x => f (ε ^ 3) c x + f (ε ^ 4) d x) cube := (i _ _).add (i _ _)
  change ∫ x in cube, ((f ε a x + f (ε ^ 2) b x) + (f (ε ^ 3) c x + f (ε ^ 4) d x)) = 0
  rw [integral_add i12 i34, integral_add (i _ _) (i _ _), integral_add (i _ _) (i _ _), z _ ha,
    z _ hb, z _ hc, z _ hd]
  simp

/-- For every tolerance there is a small amplitude for which `h(lam)` and the determinant are
bounded by constants plus mean-zero oscillations, with a strict gain in the first one. -/
theorem periodic_energy {ρ : ℝ} (hρ : 0 < ρ) : ∃ (ε γ : ℝ), 0 < γ ∧
    (∀ x i j, |grad (ψ ε) x i j| ≤ ρ) ∧ (∀ x, nd (F0 + grad (ψ ε) x) ≤ ρ) ∧
    (∀ x, hF (F0 + grad (ψ ε) x) ≤ -(3 * γ) + osc LE1 LE2 LE3 LE4 ε x) ∧
    (∀ x, det (F0 + grad (ψ ε) x) ≤ 6 + γ + osc LJ1 LJ2 LJ3 LJ4 ε x) := by
  obtain ⟨C1, hC1, B1⟩ := entries_small
  obtain ⟨C2, hC2, B2⟩ := lam_small
  obtain ⟨C3, ε₀, hC3, hε₀, hε₀1, B3⟩ := lam_approx
  obtain ⟨L, r, hL, hr, B4⟩ := h_lip
  obtain ⟨C5, hC5, B5⟩ := je_h.remainder
  obtain ⟨C6, hC6, B6⟩ := je_det'.remainder
  let κ : ℝ := 16491082008699631 / 42088456129500000
  have hκ : 0 < κ := by norm_num [κ]
  let S := C1 / ρ + C2 / ρ + (C2 + C3) / r + (L * C3 + C5) / (κ / 4) + C6 / (κ / 4) + 1
  have hS : 0 < S := by positivity
  let ε := min ε₀ (1 / (2 * S))
  have hε : 0 < ε := by positivity
  have hεa : |ε| = ε := abs_of_pos hε
  have hεε : |ε| ≤ ε₀ := by rw [hεa]; exact min_le_left _ _
  have hε1 : |ε| ≤ 1 := hεε.trans hε₀1
  have hSε : S * ε ≤ 1 / 2 := by
    have : ε ≤ 1 / (2 * S) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- each summand of `S`
  have part : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → a / b ≤ S → a * ε ≤ b / 2 := by
    intro a b ha hb hab
    have : a / b * ε ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hab hε.le).trans hSε
    rw [div_mul_eq_mul_div, div_le_iff₀ hb] at this
    linarith
  have t1 : 0 ≤ C1 / ρ := by positivity
  have t2 : 0 ≤ C2 / ρ := by positivity
  have t3 : 0 ≤ (C2 + C3) / r := by positivity
  have t4 : 0 ≤ (L * C3 + C5) / (κ / 4) := by positivity
  have t5 : 0 ≤ C6 / (κ / 4) := by positivity
  have s1 := part hC1 hρ (by simp only [S]; linarith)
  have s2 := part hC2 hρ (by simp only [S]; linarith)
  have s3 := part (by positivity) hr (show (C2 + C3) / r ≤ S by simp only [S]; linarith)
  have s4 := part (by positivity) (by positivity)
    (show (L * C3 + C5) / (κ / 4) ≤ S by simp only [S]; linarith)
  have s5 := part hC6 (by positivity) (show C6 / (κ / 4) ≤ S by simp only [S]; linarith)
  have e4 : 0 < ε ^ 4 := by positivity
  have h54 : ε ^ 5 = ε * ε ^ 4 := by ring
  have hε1' : ε ≤ 1 := by rwa [hεa] at hε1
  have h5le : ε ^ 5 ≤ ε := by
    calc ε ^ 5 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1' (by norm_num)
      _ = ε := pow_one ε
  refine ⟨ε, κ / 4 * ε ^ 4, by positivity, fun x i j => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [grad_ψ]
    exact (B1 ε _ hε1 i j).trans (by rw [hεa]; linarith)
  · obtain ⟨a, b, c⟩ := B2 ε (pX x, pY x) hε1
    rw [hεa] at a b c
    rw [grad_ψ]
    exact max_le (a.trans (by linarith)) (max_le (b.trans (by linarith)) (c.trans (by linarith)))
  · obtain ⟨a, b, c⟩ := B2 ε (pX x, pY x) hε1
    obtain ⟨a', b', c'⟩ := B3 ε (pX x, pY x) hεε
    have hh := (abs_le.1 (B5 ε (pX x, pY x) hε1)).2
    rw [hεa] at a b c a' b' c' hh
    rw [grad_ψ]
    change h (lam (FF ε (pX x, pY x)) 0 - 1) (lam (FF ε (pX x, pY x)) 1 - 2)
      (lam (FF ε (pX x, pY x)) 2 - 3) ≤ _
    generalize lam (FF ε (pX x, pY x)) 0 = m0 at *
    generalize lam (FF ε (pX x, pY x)) 1 = m1 at *
    generalize lam (FF ε (pX x, pY x)) 2 = m2 at *
    have cc : C3 * ε ^ 5 ≤ C3 * ε := mul_le_mul_of_nonneg_left h5le hC3
    have nb : ∀ {u v c : ℝ}, |u - c| ≤ C2 * ε → |v - u| ≤ C3 * ε ^ 5 → |v - c| < r := by
      intro u v c h1 h2
      have := abs_add_le (v - u) (u - c)
      rw [sub_add_sub_cancel] at this
      linarith
    have n0 : ∀ {u c : ℝ}, |u - c| ≤ C2 * ε → |u - c| < r := by
      intro u c h1
      have : 0 ≤ C3 * ε := by positivity
      linarith
    have sw : ∀ {u v c : ℝ}, |v - u| ≤ C3 * ε ^ 5 → |u - c - (v - c)| ≤ C3 * ε ^ 5 := by
      intro u v c h
      rwa [sub_sub_sub_cancel_right, abs_sub_comm]
    have hl := (abs_le.1 (B4 _ _ _ _ _ _ _ (n0 a) (n0 b) (n0 c) (nb a a') (nb b b') (nb c c')
      (sw a') (sw b') (sw c'))).2
    have fin : (L * C3 + C5) * ε ^ 5 ≤ κ / 4 * ε ^ 4 := by
      rw [h54, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) e4.le
    simp only [osc]
    have hκ' : κ = 16491082008699631 / 42088456129500000 := rfl
    rw [show (-(3 * (κ / 4 * ε ^ 4)) : ℝ) = -(κ * ε ^ 4) + κ / 4 * ε ^ 4 by ring]
    rw [hκ'] at fin ⊢
    linarith
  · have hh := (abs_le.1 (B6 ε (pX x, pY x) hε1)).2
    rw [hεa] at hh
    rw [grad_ψ]
    change det (FF ε (pX x, pY x)) ≤ _
    have fin : C6 * ε ^ 5 ≤ κ / 4 * ε ^ 4 := by
      rw [h54, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) e4.le
    simp only [osc]
    linarith

lemma hF_F0 : hF F0 = 0 := by
  obtain ⟨a, b, c⟩ := dd_F0
  simp [hF, a, b, c, h]

lemma nd_F0 : nd F0 = 0 := by
  obtain ⟨a, b, c⟩ := dd_F0
  simp [nd, a, b, c]

lemma PF_F0 (R : ℝ) : PF R F0 = -(R / 10) := by
  obtain ⟨a, b, c⟩ := dd_F0
  simp [PF, Pd, a, b, c]

lemma W_F0 {R : ℝ} (hR : 0 < R) : W R F0 = 0 := by
  unfold W
  rw [if_pos (by rwa [nd_F0]), hF_F0, PF_F0]
  exact max_eq_left (by linarith)

/-- Near `F₀` the energy `W` equals `hF`. -/
lemma exists_W_eq {R : ℝ} (hR : 0 < R) : ∃ η > 0, ∀ F : M3, nd F ≤ η → W R F = hF F := by
  obtain ⟨m, hm⟩ : ∃ m, m = min (R / 2) (min (R / 1000) (1 / 100)) := ⟨_, rfl⟩
  refine ⟨m, by rw [hm]; positivity, fun F hFη => ?_⟩
  have m1 : m ≤ R / 2 := by rw [hm]; exact min_le_left _ _
  have m2 : m ≤ R / 1000 := by rw [hm]; exact (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ 1 / 100 := by rw [hm]; exact (min_le_right _ _).trans (min_le_right _ _)
  unfold W
  rw [if_pos (by linarith)]
  refine max_eq_left ?_
  obtain ⟨a1, a2, a3⟩ := le_nd F
  have b1 := a1.trans hFη; have b2 := a2.trans hFη; have b3 := a3.trans hFη
  have low := h_sub_linear_ge b1 b2 b3 (by linarith)
  have m0 : 0 ≤ m := (abs_nonneg _).trans b1
  unfold hF PF Pd
  nlinarith

/-- Smooth compactly supported competitors for `W`, with arbitrarily small gradient. -/
theorem W_competitor {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ, TestField φ ∧ (∀ x i j, |grad φ x i j| < ρ) ∧
      IntegrableOn (fun x => W R (F0 + grad φ x)) cube ∧
      ∫ x in cube, W R (F0 + grad φ x) < W R F0 := by
  obtain ⟨η, hη, hW⟩ := exists_W_eq hR
  obtain ⟨ε, γ, hγ, e1, e2, e3, -⟩ := periodic_energy (show 0 < min η (ρ / 2) by positivity)
  obtain ⟨M, hM0, hM⟩ := ψ_bound ε
  refine cutoff (continuous_W hR hR') F0 (contDiff_ψ ε) hM hM0
    (show 0 ≤ ρ / 2 by positivity) (fun x i j => (e1 x i j).trans (min_le_right _ _))
    (by linarith) (continuous_osc LE1 LE2 LE3 LE4 ε) (c := -(3 * γ)) (by rw [W_F0 hR]; linarith)
    (fun x => ?_) (fun k hk => avg_osc LE1_ok LE2_ok LE3_ok LE4_ok ε hk)
  rw [hW _ ((e2 x).trans (min_le_left _ _))]
  exact e3 x

end Morrey
