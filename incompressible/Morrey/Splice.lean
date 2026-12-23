import Mathlib
import Morrey.Defs

/-! # Calculus along lines, and the splice -/

open Set Filter Topology

namespace Morrey

section deriv
variable {u v : ℝ → ℝ} {u' v' s : ℝ}

lemma hasDerivAt_G (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => G (u t) (v t)) (Gu (u s) (v s) * u' + Gv (u s) (v s) * v') s := by
  have := ((((hu.const_mul (255 / 8)).sub ((hu.pow 2).const_mul (2311 / 256))).sub
    ((hv.pow 2).const_mul (4489 / 256))).add ((hu.pow 3).const_mul (589471 / 130560))).add
    ((hu.mul (hv.pow 2)).const_mul (5190529 / 130560)) |>.add ((hu.pow 4).const_mul 18)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp only [Gu, Gv, Pi.pow_apply]; push_cast; ring
  · simp only [G, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]

lemma hasDerivAt_Gu (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => Gu (u t) (v t)) (Guu (u s) * u' + Guv (v s) * v') s := by
  have := ((((hu.const_mul (2311 / 128)).const_sub (255 / 8)).add
    ((hu.pow 2).const_mul (589471 / 43520))).add ((hv.pow 2).const_mul (5190529 / 130560))).add
    ((hu.pow 3).const_mul 72)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp only [Guu, Guv]; push_cast; ring
  · simp only [Gu, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]

lemma hasDerivAt_Gv (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => Gv (u t) (v t)) (Guv (v s) * u' + Gvv (u s) * v') s := by
  have := (hv.const_mul (-(4489 / 128))).add ((hu.mul hv).const_mul (5190529 / 65280))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp only [Guv, Gvv]; ring
  · simp only [Gv, Pi.add_apply, Pi.mul_apply]
end deriv

/-- Convexity of `G(u(s),v(s))` on an open interval where `D2 ≥ 0`. -/
theorem convexOn_G_line (m₀ m₁ m₂ n₀ n₁ n₂ x y : ℝ)
    (h : ∀ s ∈ Ioo x y, 0 ≤ D2 (uu (m₀ + s * m₁ + s ^ 2 * m₂) (n₀ + s * n₁ + s ^ 2 * n₂))
      (vv (m₀ + s * m₁ + s ^ 2 * m₂) (n₀ + s * n₁ + s ^ 2 * n₂)) m₂ n₂
      (m₁ + 2 * s * m₂) (n₁ + 2 * s * n₂)) :
    ConvexOn ℝ (Ioo x y) (fun s => G (uu (m₀ + s * m₁ + s ^ 2 * m₂) (n₀ + s * n₁ + s ^ 2 * n₂))
      (vv (m₀ + s * m₁ + s ^ 2 * m₂) (n₀ + s * n₁ + s ^ 2 * n₂))) := by
  set u : ℝ → ℝ := fun s => uu (m₀ + s * m₁ + s ^ 2 * m₂) (n₀ + s * n₁ + s ^ 2 * n₂) with hudef
  set v : ℝ → ℝ := fun s => vv (m₀ + s * m₁ + s ^ 2 * m₂) (n₀ + s * n₁ + s ^ 2 * n₂) with hvdef
  let u₁ : ℝ → ℝ := fun s => 8 / 255 * ((m₁ + 2 * s * m₂) + (n₁ + 2 * s * n₂))
  let v₁ : ℝ → ℝ := fun s => 8 / 225 * ((m₁ + 2 * s * m₂) - (n₁ + 2 * s * n₂))
  have hq : ∀ c₀ c₁ c₂ s : ℝ, HasDerivAt (fun s : ℝ => c₀ + s * c₁ + s ^ 2 * c₂)
      (c₁ + 2 * s * c₂) s := by
    intro c₀ c₁ c₂ s
    have := (((hasDerivAt_id s).mul_const c₁).const_add c₀).add
      (((hasDerivAt_id s).pow 2).mul_const c₂)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp
    · simp
  have hl : ∀ c₁ c₂ s : ℝ, HasDerivAt (fun s : ℝ => c₁ + 2 * s * c₂) (2 * c₂) s := by
    intro c₁ c₂ s
    have := (((hasDerivAt_id s).const_mul 2).mul_const c₂).const_add c₁
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp
    · simp
  have hu : ∀ s, HasDerivAt u (u₁ s) s := fun s =>
    (((hq m₀ m₁ m₂ s).sub_const _).add ((hq n₀ n₁ n₂ s).sub_const _)).const_mul _
  have hv : ∀ s, HasDerivAt v (v₁ s) s := fun s =>
    ((hq m₀ m₁ m₂ s).sub (hq n₀ n₁ n₂ s)).const_mul _
  have hu₁ : ∀ s, HasDerivAt u₁ (8 / 255 * (2 * m₂ + 2 * n₂)) s := fun s =>
    ((hl m₁ m₂ s).add (hl n₁ n₂ s)).const_mul _
  have hv₁ : ∀ s, HasDerivAt v₁ (8 / 225 * (2 * m₂ - 2 * n₂)) s := fun s =>
    ((hl m₁ m₂ s).sub (hl n₁ n₂ s)).const_mul _
  have d1 : ∀ s, HasDerivAt (fun s => G (u s) (v s))
      (Gu (u s) (v s) * u₁ s + Gv (u s) (v s) * v₁ s) s := fun s => hasDerivAt_G (hu s) (hv s)
  have d2 : ∀ s, HasDerivAt (fun s => Gu (u s) (v s) * u₁ s + Gv (u s) (v s) * v₁ s)
      (D2 (u s) (v s) m₂ n₂ (m₁ + 2 * s * m₂) (n₁ + 2 * s * n₂)) s := by
    intro s
    refine (((hasDerivAt_Gu (hu s) (hv s)).mul (hu₁ s)).add
      ((hasDerivAt_Gv (hu s) (hv s)).mul (hv₁ s))).congr_deriv ?_
    simp only [D2, u₁, v₁]; ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo x y)
    (fun s _ => (d1 s).continuousAt.continuousWithinAt)
    (fun s _ => (d1 s).hasDerivWithinAt) (fun s _ => (d2 s).hasDerivWithinAt) ?_
  intro s hs
  rw [interior_Ioo] at hs
  exact h s hs

/-- `P` is convex along any curve on which `|F|²` and `|F⁻¹|²` are convex. -/
theorem convexOn_P {m n : ℝ → ℝ} (r : ℝ) (hm : ConvexOn ℝ univ m) (hn : ConvexOn ℝ univ n) :
    ConvexOn ℝ univ (fun s => P r (uu (m s) (n s)) (vv (m s) (n s))) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq hpq
  have h1 := hm.2 (mem_univ x) (mem_univ y) hp hq hpq
  have h2 := hn.2 (mem_univ x) (mem_univ y) hp hq hpq
  simp only [smul_eq_mul] at h1 h2 ⊢
  generalize m (p * x + q * y) = mz at *
  generalize n (p * x + q * y) = nz at *
  generalize m x = mx at *
  generalize m y = my at *
  generalize n x = nx at *
  generalize n y = ny at *
  obtain rfl : q = 1 - p := by linarith
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self (uu mx nx)) hp
  have a2 := mul_le_mul_of_nonneg_left (neg_abs_le (uu mx nx)) hp
  have a3 := mul_le_mul_of_nonneg_left (le_abs_self (vv mx nx)) hp
  have a4 := mul_le_mul_of_nonneg_left (neg_abs_le (vv mx nx)) hp
  have b1 := mul_le_mul_of_nonneg_left (le_abs_self (uu my ny)) hq
  have b2 := mul_le_mul_of_nonneg_left (neg_abs_le (uu my ny)) hq
  have b3 := mul_le_mul_of_nonneg_left (le_abs_self (vv my ny)) hq
  have b4 := mul_le_mul_of_nonneg_left (neg_abs_le (vv my ny)) hq
  simp only [P]
  generalize |uu mx nx| = X1 at *
  generalize |vv mx nx| = X2 at *
  generalize |uu my ny| = Y1 at *
  generalize |vv my ny| = Y2 at *
  rcases abs_choice (uu mz nz) with e | e <;> rcases abs_choice (vv mz nz) with e' | e' <;>
    rw [e, e'] <;> simp only [uu, vv] at * <;> linarith

lemma G_le {u v : ℝ} (hu : |u| ≤ 1 / 10) : G u v ≤ 255 / 8 * u := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  have a : 0 ≤ u ^ 2 * (2311 / 256 - 589471 / 130560 * u - 18 * u ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have b : 0 ≤ v ^ 2 * (4489 / 256 - 5190529 / 130560 * u) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  simp only [G]; linarith

/-- Outside the half box the spliced function is `P`. -/
lemma W_eq_P {r u v : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (h : r / 2 ≤ |u| ∨ r / 2 ≤ |v|) :
    W r u v = P r u v := by
  unfold W
  split_ifs with hb
  · refine max_eq_right ?_
    have := G_le (u := u) (v := v) (by linarith [hb.1])
    have h1 := abs_nonneg u
    have h2 := abs_nonneg v
    simp only [P]
    rcases h with h | h <;> linarith
  · rfl

lemma W_eq_max {r u v : ℝ} (h1 : |u| < r) (h2 : |v| < r) : W r u v = max (G u v) (P r u v) := by
  unfold W; rw [if_pos ⟨h1, h2⟩]

/-- Dichotomy: near any point, `W` is `max G P` inside the box, or `P`. -/
lemma W_local {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (w : ℝ × ℝ) :
    (∀ᶠ z in 𝓝 w, |z.1| < r ∧ |z.2| < r) ∨ (∀ᶠ z in 𝓝 w, W r z.1 z.2 = P r z.1 z.2) := by
  have c1 : Continuous fun z : ℝ × ℝ => |z.1| := by fun_prop
  have c2 : Continuous fun z : ℝ × ℝ => |z.2| := by fun_prop
  by_cases h : |w.1| < r ∧ |w.2| < r
  · left
    exact (c1.continuousAt.eventually (gt_mem_nhds h.1)).and
      (c2.continuousAt.eventually (gt_mem_nhds h.2))
  · right
    rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · filter_upwards [c1.continuousAt.eventually (lt_mem_nhds (show r / 2 < |w.1| by linarith))]
        with z hz
      exact W_eq_P hr hr' (Or.inl hz.le)
    · filter_upwards [c2.continuousAt.eventually (lt_mem_nhds (show r / 2 < |w.2| by linarith))]
        with z hz
      exact W_eq_P hr hr' (Or.inr hz.le)

theorem continuous_W {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) :
    Continuous fun z : ℝ × ℝ => W r z.1 z.2 := by
  have hP : Continuous fun z : ℝ × ℝ => P r z.1 z.2 := by unfold P; fun_prop
  have hG : Continuous fun z : ℝ × ℝ => G z.1 z.2 := by unfold G; fun_prop
  rw [continuous_iff_continuousAt]
  intro w
  rcases W_local hr hr' w with h | h
  · exact (hG.max hP).continuousAt.congr (h.mono fun z hz => (W_eq_max hz.1 hz.2).symm)
  · exact hP.continuousAt.congr (h.mono fun z hz => hz.symm)

end Morrey
