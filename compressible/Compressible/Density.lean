import Mathlib
import Compressible.Form
import Compressible.LocalConvex

/-! # The stored energy `W` and its convexity along all rank-one lines -/

open Matrix Filter Topology Set

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- `d = lam F - (1,2,3)`. -/
noncomputable def dd1 (F : M3) : ℝ := lam F 0 - 1
noncomputable def dd2 (F : M3) : ℝ := lam F 1 - 2
noncomputable def dd3 (F : M3) : ℝ := lam F 2 - 3

@[fun_prop] lemma continuous_dd1 : Continuous dd1 := (continuous_lam 0).sub continuous_const
@[fun_prop] lemma continuous_dd2 : Continuous dd2 := (continuous_lam 1).sub continuous_const
@[fun_prop] lemma continuous_dd3 : Continuous dd3 := (continuous_lam 2).sub continuous_const

/-- The convex comparison function in the variables `d`. -/
noncomputable def Pd (R x y z : ℝ) : ℝ := y + 2 * z + 1 / 4 * (|x| + |y| + |z|) - R / 10

noncomputable def PF (R : ℝ) (F : M3) : ℝ := Pd R (dd1 F) (dd2 F) (dd3 F)
noncomputable def hF (F : M3) : ℝ := h (dd1 F) (dd2 F) (dd3 F)

/-- `|d|_∞`. -/
noncomputable def nd (F : M3) : ℝ := max |dd1 F| (max |dd2 F| |dd3 F|)

open Classical in
/-- The stored energy. -/
noncomputable def W (R : ℝ) (F : M3) : ℝ := if nd F < R then max (hF F) (PF R F) else PF R F

lemma continuous_PF (R : ℝ) : Continuous (PF R) := by unfold PF Pd; fun_prop
lemma continuous_hF : Continuous hF := by unfold hF; fun_prop
lemma continuous_nd : Continuous nd := by unfold nd; fun_prop

lemma PF_le_W (R : ℝ) (F : M3) : PF R F ≤ W R F := by
  unfold W; split_ifs
  · exact le_max_right _ _
  · exact le_rfl

lemma hF_le_W {R : ℝ} {F : M3} (h : nd F < R) : hF F ≤ W R F := by
  unfold W; rw [if_pos h]; exact le_max_left _ _

lemma W_eq_or (R : ℝ) (F : M3) : W R F = PF R F ∨ (nd F < R ∧ W R F = hF F) := by
  unfold W; split_ifs with hc
  · rcases max_choice (hF F) (PF R F) with e | e
    · right; exact ⟨hc, e⟩
    · left; exact e
  · left; rfl

lemma W_iso (R : ℝ) {Q T : M3} (hQ : Q ∈ SO) (hT : T ∈ SO) (F : M3) : W R (Q * F * T) = W R F := by
  have h1 : nd (Q * F * T) = nd F := by simp only [nd, dd1, dd2, dd3, lam_iso hQ hT]
  have h2 : hF (Q * F * T) = hF F := by simp only [hF, dd1, dd2, dd3, lam_iso hQ hT]
  have h3 : PF R (Q * F * T) = PF R F := by simp only [PF, dd1, dd2, dd3, lam_iso hQ hT]
  unfold W
  by_cases hc : nd F < R
  · rw [if_pos (by rwa [h1]), if_pos hc, h2, h3]
  · rw [if_neg (by rwa [h1]), if_neg hc, h3]

/-- Monomials of degree at least two are bounded by `m²`. -/
lemma mono_le {x y z m : ℝ} (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m) (h1 : m ≤ 1)
    (a b c : ℕ) (h : 2 ≤ a + b + c) : |x ^ a * y ^ b * z ^ c| ≤ m ^ 2 := by
  have h0 : 0 ≤ m := (abs_nonneg x).trans hx
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  calc |x| ^ a * |y| ^ b * |z| ^ c ≤ m ^ a * m ^ b * m ^ c := by gcongr
    _ = m ^ (a + b + c) := by rw [pow_add, pow_add]
    _ ≤ m ^ 2 := pow_le_pow_of_le_one h0 h1 h

lemma h_sub_linear_le {x y z m : ℝ} (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m) (h1 : m ≤ 1) :
    h x y z ≤ y + 2 * z + 13 * m ^ 2 := by
  have M := mono_le hx hy hz h1
  have b := fun a b c h => abs_le.1 (M a b c h)
  have b2 := (b 2 0 0 (by norm_num)).2
  have b3 := (b 0 2 0 (by norm_num)).2
  have b4 := (b 0 0 2 (by norm_num)).2
  have b5 := (b 1 1 0 (by norm_num)).2
  have b6 := (b 1 0 1 (by norm_num)).2
  have b7 := (b 0 1 1 (by norm_num)).2
  have b8 := (b 3 0 0 (by norm_num)).1
  have b9 := (b 2 1 0 (by norm_num)).1
  have b10 := (b 2 0 1 (by norm_num)).1
  have b11 := (b 1 2 0 (by norm_num)).1
  have b12 := (b 0 3 0 (by norm_num)).1
  have b13 := (b 0 2 1 (by norm_num)).1
  have b14 := (b 4 0 0 (by norm_num)).2
  have b15 := (b 3 1 0 (by norm_num)).2
  have b16 := (b 3 0 1 (by norm_num)).1
  have b17 := (b 2 2 0 (by norm_num)).2
  have b18 := (b 2 1 1 (by norm_num)).1
  have b19 := (b 2 0 2 (by norm_num)).1
  have b20 := (b 1 3 0 (by norm_num)).2
  have b21 := (b 1 2 1 (by norm_num)).1
  have b22 := (b 1 1 2 (by norm_num)).1
  have b23 := (b 1 0 3 (by norm_num)).2
  have b24 := (b 0 4 0 (by norm_num)).2
  have b25 := (b 0 3 1 (by norm_num)).2
  have b26 := (b 0 2 2 (by norm_num)).2
  have b27 := (b 0 1 3 (by norm_num)).2
  have b28 := (b 0 0 4 (by norm_num)).2
  unfold h
  linarith [sq_nonneg m]

lemma h_sub_linear_ge {x y z m : ℝ} (hx : |x| ≤ m) (hy : |y| ≤ m) (hz : |z| ≤ m) (h1 : m ≤ 1) :
    y + 2 * z - 13 * m ^ 2 ≤ h x y z := by
  have M := mono_le hx hy hz h1
  have b := fun a b c h => abs_le.1 (M a b c h)
  have b2 := (b 2 0 0 (by norm_num)).1
  have b3 := (b 0 2 0 (by norm_num)).1
  have b4 := (b 0 0 2 (by norm_num)).1
  have b5 := (b 1 1 0 (by norm_num)).1
  have b6 := (b 1 0 1 (by norm_num)).1
  have b7 := (b 0 1 1 (by norm_num)).1
  have b8 := (b 3 0 0 (by norm_num)).2
  have b9 := (b 2 1 0 (by norm_num)).2
  have b10 := (b 2 0 1 (by norm_num)).2
  have b11 := (b 1 2 0 (by norm_num)).2
  have b12 := (b 0 3 0 (by norm_num)).2
  have b13 := (b 0 2 1 (by norm_num)).2
  have b14 := (b 4 0 0 (by norm_num)).1
  have b15 := (b 3 1 0 (by norm_num)).1
  have b16 := (b 3 0 1 (by norm_num)).2
  have b17 := (b 2 2 0 (by norm_num)).1
  have b18 := (b 2 1 1 (by norm_num)).2
  have b19 := (b 2 0 2 (by norm_num)).2
  have b20 := (b 1 3 0 (by norm_num)).1
  have b21 := (b 1 2 1 (by norm_num)).2
  have b22 := (b 1 1 2 (by norm_num)).2
  have b23 := (b 1 0 3 (by norm_num)).1
  have b24 := (b 0 4 0 (by norm_num)).1
  have b25 := (b 0 3 1 (by norm_num)).1
  have b26 := (b 0 2 2 (by norm_num)).1
  have b27 := (b 0 1 3 (by norm_num)).1
  have b28 := (b 0 0 4 (by norm_num)).1
  unfold h
  linarith [sq_nonneg m]

lemma le_nd (F : M3) : |dd1 F| ≤ nd F ∧ |dd2 F| ≤ nd F ∧ |dd3 F| ≤ nd F :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- In the outer shell of the box, `h ≤ P`. -/
lemma hF_le_PF {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) {F : M3} (h1 : 3 / 5 * R ≤ nd F)
    (h2 : nd F ≤ R) : hF F ≤ PF R F := by
  obtain ⟨a1, a2, a3⟩ := le_nd F
  have hh := h_sub_linear_le (a1.trans h2) (a2.trans h2) (a3.trans h2) (by linarith)
  have hs : nd F ≤ |dd1 F| + |dd2 F| + |dd3 F| := by
    have := abs_nonneg (dd1 F); have := abs_nonneg (dd2 F); have := abs_nonneg (dd3 F)
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  unfold hF PF Pd
  nlinarith

lemma W_eq_PF {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) {F : M3} (h1 : 3 / 5 * R ≤ nd F) :
    W R F = PF R F := by
  unfold W; split_ifs with hc
  · exact max_eq_right (hF_le_PF hR hR' h1 hc.le)
  · rfl

theorem continuous_W {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 260) : Continuous (W R) := by
  rw [continuous_iff_continuousAt]
  intro F
  by_cases hc : nd F < R
  · refine (continuous_hF.max (continuous_PF R)).continuousAt.congr ?_
    filter_upwards [continuous_nd.continuousAt.eventually (gt_mem_nhds hc)] with G hG
    unfold W; rw [if_pos hG]
  · refine (continuous_PF R).continuousAt.congr ?_
    filter_upwards [continuous_nd.continuousAt.eventually
      (lt_mem_nhds (show 3 / 5 * R < nd F by linarith))] with G hG
    exact (W_eq_PF hR hR' hG.le).symm

/-- `a·d` is `K a` up to a constant. -/
lemma PF_convex (R : ℝ) (F G : M3) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    PF R (p • F + q • G) ≤ p * PF R F + q * PF R G := by
  have key : ∀ s1 s2 s3 : ℝ, |s1| ≤ 1 → |s2| ≤ 1 → |s3| ≤ 1 → ∀ H : M3,
      K ![s1 / 4, 1 + s2 / 4, 2 + s3 / 4] H = s1 / 4 * lam H 0 + (1 + s2 / 4) * lam H 1
        + (2 + s3 / 4) * lam H 2 := by
    intro s1 s2 s3 h1 h2 h3 H
    have h1 := abs_le.1 h1; have h2 := abs_le.1 h2; have h3 := abs_le.1 h3
    refine (lam_spec H).2.2.2 _ ⟨?_, ?_, ?_⟩ <;> simp <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1]
  have sg : ∀ x : ℝ, ∃ s, |s| ≤ 1 ∧ |x| = s * x := by
    intro x
    rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨1, by norm_num, by rw [e]; ring⟩
    · exact ⟨-1, by norm_num, by rw [e]; ring⟩
  have le : ∀ {s : ℝ} (x : ℝ), |s| ≤ 1 → s * x ≤ |x| := by
    intro s x hs
    calc s * x ≤ |s * x| := le_abs_self _
      _ = |s| * |x| := abs_mul _ _
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = |x| := one_mul _
  obtain ⟨s1, b1, e1⟩ := sg (dd1 (p • F + q • G))
  obtain ⟨s2, b2, e2⟩ := sg (dd2 (p • F + q • G))
  obtain ⟨s3, b3, e3⟩ := sg (dd3 (p • F + q • G))
  have hK := K_convex ![s1 / 4, 1 + s2 / 4, 2 + s3 / 4] F G hp hq
  simp only [key s1 s2 s3 b1 b2 b3] at hK
  have f1 := mul_le_mul_of_nonneg_left (le (dd1 F) b1) hp
  have f2 := mul_le_mul_of_nonneg_left (le (dd2 F) b2) hp
  have f3 := mul_le_mul_of_nonneg_left (le (dd3 F) b3) hp
  have g1 := mul_le_mul_of_nonneg_left (le (dd1 G) b1) hq
  have g2 := mul_le_mul_of_nonneg_left (le (dd2 G) b2) hq
  have g3 := mul_le_mul_of_nonneg_left (le (dd3 G) b3) hq
  simp only [PF, Pd, e1, e2, e3]
  obtain rfl : q = 1 - p := by linarith
  simp only [dd1, dd2, dd3] at *
  linarith

/-- For small `R`, all points of the box satisfy `Good`. -/
theorem exists_radius : ∃ R₀ > 0, R₀ ≤ 1 / 260 ∧ ∀ F : M3, nd F < R₀ →
    Good (dd1 F) (dd2 F) (dd3 F) := by
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 eventually_good
  refine ⟨min r (1 / 260), by positivity, min_le_right _ _, fun F hFr => ?_⟩
  obtain ⟨a1, a2, a3⟩ := le_nd F
  have hr' : nd F < r := hFr.trans_le (min_le_left _ _)
  refine H (y := (dd1 F, dd2 F, dd3 F)) ?_
  rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs]
  exact max_lt (a1.trans_lt hr') (max_lt (a2.trans_lt hr') (a3.trans_lt hr'))

lemma mul_vecMulVec_mul (Q T : M3) (a b : E3) :
    Q * vecMulVec a b * T = vecMulVec (Q *ᵥ a) (b ᵥ* T) := by
  rw [mul_vecMulVec, vecMulVec_mul]

/-- Second differences of `h(lam F - (1,2,3))` on rank-one lines. -/
theorem hF_second_diff {F : M3} (g : Good (dd1 F) (dd2 F) (dd3 F)) (a b : E3) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ t, 0 < t → t < δ → 2 * hF F ≤
      hF (F + (-t) • vecMulVec a b) + hF (F + t • vecMulVec a b) + ε * t ^ 2 := by
  have hx := abs_lt.1 g.hx; have hy := abs_lt.1 g.hy; have hz := abs_lt.1 g.hz
  simp only [dd1, dd2, dd3] at hx hy hz
  have hdet : det F ≠ 0 := by
    rw [(lam_spec F).2.1]
    have h1 : 0 < lam F 0 := by linarith [hx.1]
    have h2 : 0 < lam F 1 := by linarith [hy.1]
    have h3 : 0 < lam F 2 := by linarith [hz.1]
    positivity
  obtain ⟨Q, T, l, hQ, hT, hl, hFe⟩ := exists_svd F hdet
  have hL : lam F = l := by rw [hFe, lam_iso hQ hT, lam_diagonal hl]
  let a' := Qᵀ *ᵥ a
  let b' := b ᵥ* Tᵀ
  have line : ∀ t : ℝ, F + t • vecMulVec a b = Q * (diagonal l + t • vecMulVec a' b') * T := by
    intro t
    have e : Q * vecMulVec a' b' * T = vecMulVec a b := by
      rw [mul_vecMulVec_mul, mulVec_mulVec, vecMul_vecMul, mul_eq_one_comm.1 hQ.1, hT.1,
        one_mulVec, vecMul_one]
    rw [Matrix.mul_add, Matrix.add_mul, ← hFe, Matrix.mul_smul, Matrix.smul_mul, e]
  have hlam : ∀ t : ℝ, lam (F + t • vecMulVec a b) = lam (diagonal l + t • vecMulVec a' b') :=
    fun t => by rw [line, lam_iso hQ hT]
  rw [hL] at hx hy hz
  obtain ⟨j1, j2, j3⟩ := lam_jet (l := l) (by linarith [hx.1]) (by linarith [hx.2, hy.1])
    (by linarith [hy.2, hz.1]) a' b'
  have k1 := j1.add (J2.const (-1))
  have k2 := j2.add (J2.const (-2))
  have k3 := j3.add (J2.const (-3))
  have J := J2.h_comp k1 k2 k3
  have g' := g
  simp only [dd1, dd2, dd3, hL] at g'
  have c := second_coeff_nonneg g' a' b'
  have e1 : l 0 + -1 = l 0 - 1 := by ring
  have e2 : l 1 + -2 = l 1 - 2 := by ring
  have e3 : l 2 + -3 = l 2 - 3 := by ring
  have r1 : 1 + (l 0 - 1) = l 0 := by ring
  have r2 : 2 + (l 1 - 2) = l 1 := by ring
  have r3 : 3 + (l 2 - 3) = l 2 := by ring
  rw [r1, r2, r3] at c
  simp only [add_zero, e1, e2, e3] at J
  obtain ⟨δ, hδ, H⟩ := J.second_diff c hε
  refine ⟨δ, hδ, fun t h0 h1 => ?_⟩
  have := H t h0 h1
  have h0' : lam (diagonal l + (0 : ℝ) • vecMulVec a' b') = lam F := by
    rw [← hlam, zero_smul, add_zero]
  simp only [h0'] at this
  simp only [hF, dd1, dd2, dd3, hlam, sub_eq_add_neg]
  exact this

/-- `W` is convex along every rank-one line. -/
theorem W_rankOne_convex : ∃ R₀ > 0, R₀ ≤ 1 / 260 ∧ ∀ R, 0 < R → R ≤ R₀ →
    ∀ (F : M3) (a b : E3), ConvexOn ℝ univ fun s : ℝ => W R (F + s • vecMulVec a b) := by
  obtain ⟨R₀, h0, h1, hgood⟩ := exists_radius
  refine ⟨R₀, h0, h1, fun R hR hRR F a b => ?_⟩
  have hline : Continuous fun s : ℝ => F + s • vecMulVec a b :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine convexOn_univ_of_second_diff ((continuous_W hR (hRR.trans h1)).comp hline)
    fun c ε hε => ?_
  obtain ⟨G, hG⟩ : ∃ G, G = F + c • vecMulVec a b := ⟨_, rfl⟩
  have em : ∀ t : ℝ, F + (c - t) • vecMulVec a b = G + (-t) • vecMulVec a b := fun t => by
    rw [hG, sub_smul, neg_smul]; abel
  have ep : ∀ t : ℝ, F + (c + t) • vecMulVec a b = G + t • vecMulVec a b := fun t => by
    rw [hG, add_smul]; abel
  simp only [em, ep, ← hG]
  rcases W_eq_or R G with e | ⟨hin, e⟩
  · refine ⟨1, one_pos, fun t _ _ => ?_⟩
    have hc := PF_convex R (G + (-t) • vecMulVec a b) (G + t • vecMulVec a b)
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have eG : (1 / 2 : ℝ) • (G + (-t) • vecMulVec a b) + (1 / 2 : ℝ) • (G + t • vecMulVec a b)
        = G := by
      ext i j; simp; ring
    rw [eG] at hc
    have := PF_le_W R (G + (-t) • vecMulVec a b)
    have := PF_le_W R (G + t • vecMulVec a b)
    rw [e]
    nlinarith [mul_nonneg hε.le (sq_nonneg t)]
  · obtain ⟨δ, hδ, H⟩ := hF_second_diff (hgood G (hin.trans_le hRR)) a b hε
    have hlG : Continuous fun t : ℝ => nd (G + t • vecMulVec a b) :=
      continuous_nd.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), nd (G + t • vecMulVec a b) < R :=
      hlG.continuousAt.eventually (gt_mem_nhds (by simpa using hin))
    obtain ⟨δ', hδ', H'⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min δ δ', lt_min hδ hδ', fun t h0 h1 => ?_⟩
    have h2 := H t h0 (h1.trans_le (min_le_left _ _))
    have h3 := h1.trans_le (min_le_right _ _)
    have m1 := hF_le_W (H' (show dist t 0 < δ' by rwa [Real.dist_0_eq_abs, abs_of_pos h0]))
    have m2 := hF_le_W (H' (show dist (-t) 0 < δ' by
      rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos h0]))
    rw [e]; linarith

end Morrey
