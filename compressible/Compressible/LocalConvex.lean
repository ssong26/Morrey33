import Mathlib

/-!
# A continuous, locally convex function on `ℝ` is convex
-/

open Set

namespace Morrey

/-- Maximum principle for continuous functions that are midpoint convex at small scales. -/
theorem nonpos_of_local_midpoint {g : ℝ → ℝ} (hg : Continuous g)
    (hloc : ∀ c, ∃ δ > 0, ∀ h, 0 < h → h < δ → 2 * g c ≤ g (c - h) + g (c + h))
    {x y : ℝ} (hx : g x ≤ 0) (hy : g y ≤ 0) {z : ℝ} (hz : z ∈ Icc x y) : g z ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hz⟩ hg.continuousOn
  have hM : ∀ t ∈ Icc x y, g t ≤ g m := fun t ht => hmax ht
  have hmpos : 0 < g m := hpos.trans_le (hM z hz)
  -- the leftmost maximum point
  have hK : IsCompact (Icc x y ∩ g ⁻¹' {g m}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  obtain ⟨c, ⟨hc, hcm⟩, hleast⟩ := hK.exists_isLeast ⟨m, hm, rfl⟩
  have hcm' : g c = g m := hcm
  have hxc : x < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hcy : c < y := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  obtain ⟨δ, hδ, hmid⟩ := hloc c
  obtain ⟨h, hh0, hh⟩ : ∃ h, 0 < h ∧ h < min δ (min (c - x) (y - c)) :=
    exists_between (lt_min hδ (lt_min (by linarith) (by linarith)))
  obtain ⟨h1, h23⟩ := lt_min_iff.1 hh
  obtain ⟨h2, h3⟩ := lt_min_iff.1 h23
  have hl : c - h ∈ Icc x y := ⟨by linarith, by linarith⟩
  have hr : c + h ∈ Icc x y := ⟨by linarith, by linarith⟩
  have hne : g (c - h) ≠ g m := fun he => by
    have : c ≤ c - h := hleast ⟨hl, he⟩
    linarith
  have hlt := lt_of_le_of_ne (hM _ hl) hne
  linarith [hmid h hh0 h1, hM _ hr]

/-- Midpoint version of (e). -/
theorem convexOn_univ_of_local_midpoint {f : ℝ → ℝ} (hf : Continuous f)
    (hloc : ∀ c, ∃ δ > 0, ∀ h, 0 < h → h < δ → 2 * f c ≤ f (c - h) + f (c + h)) :
    ConvexOn ℝ univ f := by
  have key : ∀ x y p q : ℝ, x < y → 0 ≤ p → 0 ≤ q → p + q = 1 →
      f (p * x + q * y) ≤ p * f x + q * f y := by
    intro x y p q hxy hp hq hpq
    obtain rfl : p = 1 - q := by linarith
    have hne : y - x ≠ 0 := by linarith
    set k := (f y - f x) / (y - x) with hk
    have hkmul : (y - x) * k = f y - f x := by rw [hk]; field_simp
    have hz := nonpos_of_local_midpoint (g := fun t => f t - (f x + (t - x) * k))
      (by fun_prop)
      (fun c => by
        obtain ⟨δ, hδ, H⟩ := hloc c
        exact ⟨δ, hδ, fun h h0 h1 => by have := H h h0 h1; linarith⟩)
      (x := x) (y := y) (z := (1 - q) * x + q * y) (by simp) (by linarith)
      ⟨by nlinarith, by nlinarith⟩
    have e : ((1 - q) * x + q * y - x) * k = q * (f y - f x) := by rw [← hkmul]; ring
    rw [e] at hz
    linarith
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq hpq
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with h | rfl | h
  · exact key x y p q h hp hq hpq
  · rw [← add_mul, ← add_mul, hpq, one_mul, one_mul]
  · have := key y x q p h hq hp (by linarith)
    rwa [add_comm (q * y), add_comm (q * f y)] at this

/-- (e) A continuous function that is convex near every point is convex on `ℝ`. -/
theorem convexOn_univ_of_locally_convexOn {f : ℝ → ℝ} (hf : Continuous f)
    (hloc : ∀ c, ∃ δ > 0, ConvexOn ℝ (Ioo (c - δ) (c + δ)) f) :
    ConvexOn ℝ univ f := by
  refine convexOn_univ_of_local_midpoint hf fun c => ?_
  obtain ⟨δ, hδ, H⟩ := hloc c
  refine ⟨δ, hδ, fun h h0 h1 => ?_⟩
  have := H.2 (show c - h ∈ Ioo (c - δ) (c + δ) from ⟨by linarith, by linarith⟩)
    (show c + h ∈ Ioo (c - δ) (c + δ) from ⟨by linarith, by linarith⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (1 / 2 : ℝ) * (c - h) + 1 / 2 * (c + h) = c by ring] at this
  linarith

/-- A continuous function whose second differences are at least `-ε h²` for small `h`,
for every `ε > 0`, is convex. -/
theorem convexOn_univ_of_second_diff {f : ℝ → ℝ} (hf : Continuous f)
    (hloc : ∀ c, ∀ ε > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ →
      2 * f c ≤ f (c - h) + f (c + h) + ε * h ^ 2) : ConvexOn ℝ univ f := by
  have key : ∀ ε > 0, ConvexOn ℝ univ fun s => f s + ε * s ^ 2 := by
    intro ε hε
    refine convexOn_univ_of_local_midpoint (by fun_prop) fun c => ?_
    obtain ⟨δ, hδ, H⟩ := hloc c ε hε
    refine ⟨δ, hδ, fun h h0 h1 => ?_⟩
    have := H h h0 h1
    nlinarith [mul_pos hε (mul_pos h0 h0)]
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hpos : 0 < p * x ^ 2 + q * y ^ 2 + 1 := by positivity
  have h := (key (η / (p * x ^ 2 + q * y ^ 2 + 1)) (by positivity)).2 (mem_univ x) (mem_univ y)
    hp hq hpq
  simp only [smul_eq_mul] at h
  have e : η / (p * x ^ 2 + q * y ^ 2 + 1) * (p * x ^ 2 + q * y ^ 2 + 1) = η :=
    div_mul_cancel₀ _ hpos.ne'
  generalize η / (p * x ^ 2 + q * y ^ 2 + 1) = κ at *
  have hκ : 0 < κ := by
    by_contra hle
    push Not at hle
    nlinarith
  nlinarith [mul_nonneg hκ.le (sq_nonneg (p * x + q * y))]

end Morrey
