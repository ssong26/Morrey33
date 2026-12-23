import Mathlib

/-! # Second-order expansions at `t = 0`, and a second-difference criterion for convexity -/

open Filter Topology

namespace Morrey

/-- `f t = a + b t + c t² + o(t²)` as `t → 0`. -/
def J2 (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ R : ℝ → ℝ, ContinuousAt R 0 ∧ R 0 = c ∧ ∀ᶠ t in 𝓝 0, f t = a + t * b + t ^ 2 * R t

namespace J2
variable {f g : ℝ → ℝ} {a b c a' b' c' : ℝ}

lemma poly (a b c : ℝ) : J2 (fun t => a + t * b + t ^ 2 * c) a b c :=
  ⟨fun _ => c, continuousAt_const, rfl, Eventually.of_forall fun _ => rfl⟩

lemma const (a : ℝ) : J2 (fun _ => a) a 0 0 :=
  ⟨fun _ => 0, continuousAt_const, rfl, Eventually.of_forall fun _ => by simp⟩

lemma add (hf : J2 f a b c) (hg : J2 g a' b' c') :
    J2 (fun t => f t + g t) (a + a') (b + b') (c + c') := by
  obtain ⟨R, hR, rfl, h⟩ := hf
  obtain ⟨R', hR', rfl, h'⟩ := hg
  refine ⟨fun t => R t + R' t, hR.add hR', rfl, ?_⟩
  filter_upwards [h, h'] with t e e'
  rw [e, e']; ring

lemma mul (hf : J2 f a b c) (hg : J2 g a' b' c') :
    J2 (fun t => f t * g t) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') := by
  obtain ⟨R, hR, rfl, h⟩ := hf
  obtain ⟨R', hR', rfl, h'⟩ := hg
  refine ⟨fun t => a * R' t + b * b' + R t * a' + t * (b * R' t + R t * b')
    + t ^ 2 * (R t * R' t), by fun_prop, by simp, ?_⟩
  filter_upwards [h, h'] with t e e'
  rw [e, e']; ring

lemma smul (k : ℝ) (hf : J2 f a b c) : J2 (fun t => k * f t) (k * a) (k * b) (k * c) := by
  obtain ⟨R, hR, rfl, h⟩ := hf
  refine ⟨fun t => k * R t, by fun_prop, rfl, ?_⟩
  filter_upwards [h] with t e
  rw [e]; ring

lemma congr (hf : J2 f a b c) (h : ∀ t, f t = g t) (ha : a = a') (hb : b = b') (hc : c = c') :
    J2 g a' b' c' := by
  subst ha hb hc
  have : f = g := funext h
  rwa [← this]

lemma continuousAt (hf : J2 f a b c) : ContinuousAt f 0 := by
  obtain ⟨R, hR, -, h⟩ := hf
  have : ContinuousAt (fun t => a + t * b + t ^ 2 * R t) 0 := by fun_prop
  exact this.congr (h.mono fun _ e => e.symm)

lemma eq_zero (hf : J2 f a b c) : f 0 = a := by
  obtain ⟨R, -, -, h⟩ := hf
  simpa using h.self_of_nhds

/-- Divide out a factor with nonzero limit. If `(x - m) * v` is `o(t²)` and `v → v₀ ≠ 0`,
then `m` has the same expansion as `x`. -/
lemma of_root {x m v : ℝ → ℝ} (hx : J2 x a b c) (hv : ContinuousAt v 0) (hv0 : v 0 ≠ 0)
    (h : J2 (fun t => (x t - m t) * v t) 0 0 0) : J2 m a b c := by
  obtain ⟨R, hR, rfl, h1⟩ := hx
  obtain ⟨Z, hZ, hZ0, h2⟩ := h
  refine ⟨fun t => R t - Z t / v t, hR.sub (hZ.div hv hv0), by simp [hZ0], ?_⟩
  filter_upwards [h1, h2, hv.eventually_ne hv0] with t e1 e2 e3
  have : x t - m t = t ^ 2 * (Z t / v t) := by
    field_simp; linarith
  linear_combination e1 - this

/-- Second differences of a function with nonnegative second coefficient. -/
lemma second_diff (hf : J2 f a b c) (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h, 0 < h → h < δ → 2 * f 0 ≤ f (-h) + f h + ε * h ^ 2 := by
  have h0 := hf.eq_zero
  obtain ⟨R, hR, rfl, h⟩ := hf
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), f t = a + t * b + t ^ 2 * R t ∧ -(ε / 2) < R t :=
    h.and (hR.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
  obtain ⟨e1, l1⟩ := H (show dist s 0 < δ by rwa [Real.dist_0_eq_abs, abs_of_pos hs])
  obtain ⟨e2, l2⟩ := H (show dist (-s) 0 < δ by rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos hs])
  rw [e1, e2, h0]
  nlinarith [mul_pos hs hs]

end J2
end Morrey
