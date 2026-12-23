import Mathlib

/-! # Second-order jets at the origin of the plane, with continuous remainder coefficients -/

open Filter Topology

namespace Morrey

/-- `f = c + x a + z b + x² P + x z Q + z² R` near `0`, with `P, Q, R` continuous at `0`
and with values `p, q, r` there. -/
def Jet2 (f : ℝ × ℝ → ℝ) (c a b p q r : ℝ) : Prop :=
  ∃ P Q R : ℝ × ℝ → ℝ, ContinuousAt P 0 ∧ ContinuousAt Q 0 ∧ ContinuousAt R 0 ∧
    P 0 = p ∧ Q 0 = q ∧ R 0 = r ∧
    ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), f w = c + w.1 * a + w.2 * b + w.1 ^ 2 * P w
      + w.1 * w.2 * Q w + w.2 ^ 2 * R w

namespace Jet2
variable {f g : ℝ × ℝ → ℝ} {c a b p q r c' a' b' p' q' r' : ℝ}

lemma const (k : ℝ) : Jet2 (fun _ => k) k 0 0 0 0 0 :=
  ⟨0, 0, 0, continuousAt_const, continuousAt_const, continuousAt_const, rfl, rfl, rfl,
    Eventually.of_forall fun w => by simp⟩

lemma fst : Jet2 (fun w => w.1) 0 1 0 0 0 0 :=
  ⟨0, 0, 0, continuousAt_const, continuousAt_const, continuousAt_const, rfl, rfl, rfl,
    Eventually.of_forall fun w => by simp⟩

lemma snd : Jet2 (fun w => w.2) 0 0 1 0 0 0 :=
  ⟨0, 0, 0, continuousAt_const, continuousAt_const, continuousAt_const, rfl, rfl, rfl,
    Eventually.of_forall fun w => by simp⟩

lemma add (hf : Jet2 f c a b p q r) (hg : Jet2 g c' a' b' p' q' r') :
    Jet2 (fun w => f w + g w) (c + c') (a + a') (b + b') (p + p') (q + q') (r + r') := by
  obtain ⟨P, Q, R, hP, hQ, hR, rfl, rfl, rfl, h⟩ := hf
  obtain ⟨P', Q', R', hP', hQ', hR', rfl, rfl, rfl, h'⟩ := hg
  refine ⟨fun w => P w + P' w, fun w => Q w + Q' w, fun w => R w + R' w,
    hP.add hP', hQ.add hQ', hR.add hR', rfl, rfl, rfl, ?_⟩
  filter_upwards [h, h'] with w e e'
  rw [e, e']; ring

lemma mul (hf : Jet2 f c a b p q r) (hg : Jet2 g c' a' b' p' q' r') :
    Jet2 (fun w => f w * g w) (c * c') (c * a' + a * c') (c * b' + b * c')
      (c * p' + a * a' + p * c') (c * q' + a * b' + b * a' + q * c')
      (c * r' + b * b' + r * c') := by
  obtain ⟨P, Q, R, hP, hQ, hR, rfl, rfl, rfl, h⟩ := hf
  obtain ⟨P', Q', R', hP', hQ', hR', rfl, rfl, rfl, h'⟩ := hg
  have h1 : ContinuousAt (fun w : ℝ × ℝ => w.1) 0 := continuousAt_fst
  have h2 : ContinuousAt (fun w : ℝ × ℝ => w.2) 0 := continuousAt_snd
  obtain ⟨k, hk⟩ : ∃ k : ℝ × ℝ → ℝ, k = fun w => c' + w.1 * a' + w.2 * b' + w.1 ^ 2 * P' w
      + w.1 * w.2 * Q' w + w.2 ^ 2 * R' w := ⟨_, rfl⟩
  have hcg : ContinuousAt k 0 := by rw [hk]; fun_prop
  have hk0 : k 0 = c' := by simp [hk]
  have aux : ∀ (A B : ℝ × ℝ → ℝ) (e : ℝ), ContinuousAt A 0 → ContinuousAt B 0 →
      ContinuousAt (fun w : ℝ × ℝ => c * A w + e + w.1 * a * A w + w.2 * b * A w + B w * k w) 0 := by
    intro A B e hA hB
    fun_prop
  refine ⟨fun w => c * P' w + a * a' + w.1 * a * P' w + w.2 * b * P' w + P w * k w,
    fun w => c * Q' w + (a * b' + b * a') + w.1 * a * Q' w + w.2 * b * Q' w + Q w * k w,
    fun w => c * R' w + b * b' + w.1 * a * R' w + w.2 * b * R' w + R w * k w,
    aux _ _ _ hP' hP, aux _ _ _ hQ' hQ, aux _ _ _ hR' hR, ?_, ?_, ?_, ?_⟩
  · simp [hk0]
  · simp [hk0]; ring
  · simp [hk0]
  filter_upwards [h, h'] with w e e'
  have e2 : g w = k w := by rw [e', hk]
  calc f w * g w = (c + w.1 * a + w.2 * b) * g w
        + (w.1 ^ 2 * P w + w.1 * w.2 * Q w + w.2 ^ 2 * R w) * g w := by rw [e]; ring
    _ = (c + w.1 * a + w.2 * b) * (c' + w.1 * a' + w.2 * b' + w.1 ^ 2 * P' w
          + w.1 * w.2 * Q' w + w.2 ^ 2 * R' w)
        + (w.1 ^ 2 * P w + w.1 * w.2 * Q w + w.2 ^ 2 * R w) * k w := by rw [← e', ← e2]
    _ = _ := by ring

lemma congr_fun (hf : Jet2 f c a b p q r) (h : ∀ w, f w = g w) : Jet2 g c a b p q r := by
  have : f = g := funext h
  rwa [← this]

lemma congr_coeff (hf : Jet2 f c a b p q r) (h1 : c = c') (h2 : a = a') (h3 : b = b')
    (h4 : p = p') (h5 : q = q') (h6 : r = r') : Jet2 f c' a' b' p' q' r' := by
  subst h1 h2 h3 h4 h5 h6; exact hf

lemma continuousAt (hf : Jet2 f c a b p q r) : ContinuousAt f 0 := by
  obtain ⟨P, Q, R, hP, hQ, hR, -, -, -, h⟩ := hf
  have h1 : ContinuousAt (fun w : ℝ × ℝ => w.1) 0 := continuousAt_fst
  have h2 : ContinuousAt (fun w : ℝ × ℝ => w.2) 0 := continuousAt_snd
  have : ContinuousAt (fun w : ℝ × ℝ => c + w.1 * a + w.2 * b + w.1 ^ 2 * P w
      + w.1 * w.2 * Q w + w.2 ^ 2 * R w) 0 := by fun_prop
  exact this.congr (h.mono fun _ e => e.symm)

lemma eq_zero (hf : Jet2 f c a b p q r) : f 0 = c := by
  obtain ⟨P, Q, R, -, -, -, -, -, -, h⟩ := hf
  simpa using h.self_of_nhds

/-- A jet with positive value is eventually positive. -/
lemma eventually_pos (hf : Jet2 f c a b p q r) (hc : 0 < c) : ∀ᶠ w in 𝓝 0, 0 < f w :=
  hf.continuousAt.eventually (lt_mem_nhds (by rw [hf.eq_zero]; exact hc))

/-- A critical zero with positive definite Hessian is a local minimum. -/
lemma eventually_nonneg (hf : Jet2 f 0 0 0 p q r) (hp : 0 < p) (hd : q ^ 2 < 4 * p * r) :
    ∀ᶠ w in 𝓝 0, 0 ≤ f w := by
  obtain ⟨P, Q, R, hP, hQ, hR, rfl, rfl, rfl, h⟩ := hf
  have hD : ContinuousAt (fun w => 4 * P w * R w - Q w ^ 2) 0 := by fun_prop
  filter_upwards [h, hP.eventually (lt_mem_nhds hp),
    hD.eventually (lt_mem_nhds (show 0 < 4 * P 0 * R 0 - Q 0 ^ 2 by linarith))] with w e h1 h2
  rw [e]
  have : 0 ≤ 4 * P w * (w.1 ^ 2 * P w + w.1 * w.2 * Q w + w.2 ^ 2 * R w) := by
    nlinarith [sq_nonneg (2 * P w * w.1 + Q w * w.2), mul_nonneg h2.le (sq_nonneg w.2)]
  have := nonneg_of_mul_nonneg_right this (by linarith)
  linarith

lemma inv_one_add_fst : Jet2 (fun w => (1 + w.1)⁻¹) 1 (-1) 0 1 0 0 := by
  have h1 : ContinuousAt (fun w : ℝ × ℝ => 1 + w.1) 0 := by fun_prop
  have hinv : ContinuousAt (fun w : ℝ × ℝ => (1 + w.1)⁻¹) 0 := h1.inv₀ (by simp)
  refine ⟨fun w => (1 + w.1)⁻¹, 0, 0,
    hinv, continuousAt_const, continuousAt_const,
    by simp, rfl, rfl, ?_⟩
  have : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), 0 < 1 + w.1 :=
    (show ContinuousAt (fun w : ℝ × ℝ => 1 + w.1) 0 by fun_prop).eventually
      (lt_mem_nhds (by simp))
  filter_upwards [this] with w hw
  have := hw.ne'
  simp only [Pi.zero_apply]
  field_simp
  ring

lemma inv_one_add_snd : Jet2 (fun w => (1 + w.2)⁻¹) 1 0 (-1) 0 0 1 := by
  have h1 : ContinuousAt (fun w : ℝ × ℝ => 1 + w.2) 0 := by fun_prop
  have hinv : ContinuousAt (fun w : ℝ × ℝ => (1 + w.2)⁻¹) 0 := h1.inv₀ (by simp)
  refine ⟨0, 0, fun w => (1 + w.2)⁻¹, continuousAt_const, continuousAt_const,
    hinv, rfl, rfl, by simp, ?_⟩
  have : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), 0 < 1 + w.2 :=
    (show ContinuousAt (fun w : ℝ × ℝ => 1 + w.2) 0 by fun_prop).eventually
      (lt_mem_nhds (by simp))
  filter_upwards [this] with w hw
  have := hw.ne'
  simp only [Pi.zero_apply]
  field_simp
  ring

end Jet2
end Morrey
