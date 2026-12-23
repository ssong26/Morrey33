import Mathlib
import Morrey.Diag
import Morrey.Svd
import Morrey.Splice
import Morrey.LocalConvex

/-! # Convexity of the energy on admissible rank-one lines -/

open Matrix Set Filter Topology

namespace Morrey

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

lemma vec_dot_self (x : Fin 3 → ℝ) : x ⬝ᵥ x = ∑ i, x i ^ 2 :=
  Finset.sum_congr rfl fun i _ => (sq _).symm

/-- Polynomial identity behind `(F + a⊗b)⁻¹ - F⁻¹ = -(F⁻¹a)⊗(F⁻ᵀb)`. -/
lemma det_smul_adjSlope (F : M3) (a b : Fin 3 → ℝ) (i j : Fin 3) :
    det F * adjSlope F a b i j = (b ⬝ᵥ (adjugate F *ᵥ a)) * adjugate F i j
      - (adjugate F *ᵥ a) i * ((adjugate F)ᵀ *ᵥ b) j := by
  fin_cases i <;> fin_cases j <;>
    simp [adjSlope, adjugate_fin_three, det_fin_three, vecMulVec_apply, mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

lemma adjSlope_eq {F : M3} {a b : Fin 3 → ℝ} (hF : det F = 1)
    (hc : b ⬝ᵥ (adjugate F *ᵥ a) = 0) :
    adjSlope F a b = -vecMulVec (adjugate F *ᵥ a) ((adjugate F)ᵀ *ᵥ b) := by
  ext i j
  have := det_smul_adjSlope F a b i j
  rw [hF, hc, one_mul, zero_mul, zero_sub] at this
  rw [this]; simp [vecMulVec_apply]

lemma sum_mul_rankOne (A : M3) (a b : Fin 3 → ℝ) :
    ∑ i, ∑ j, A i j * (a i * b j) = a ⬝ᵥ (A *ᵥ b) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_three]; ring

/-- The second derivative is nonnegative at every matrix of determinant one whose invariants
are close to those of the base point. -/
theorem D2_nonneg : ∃ η > 0, ∀ (F : M3) (a b : Fin 3 → ℝ), det F = 1 →
    |uF F| < η → |vF F| < η → b ⬝ᵥ (adjugate F *ᵥ a) = 0 →
    0 ≤ D2 (uF F) (vF F) ((∑ i, a i ^ 2) * ∑ j, b j ^ 2) (frobSq (adjSlope F a b))
      (2 * ∑ i, ∑ j, F i j * (a i * b j))
      (2 * ∑ i, ∑ j, adjugate F i j * adjSlope F a b i j) := by
  obtain ⟨U, hU, h0, hD⟩ := D2_diag_nonneg
  obtain ⟨η, hη, hclose⟩ := stretches_close U hU h0
  refine ⟨η / 32, by positivity, ?_⟩
  intro F a b hF hu hv hc
  obtain ⟨Q, V, l, k, hQ, hV, hl, hlk, hdet, h01, h12, hFe, hAe⟩ := exists_svd F hF
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  -- rank-one data in the principal bases
  obtain ⟨α, rfl⟩ : ∃ α, a = Q *ᵥ α := ⟨Qᵀ *ᵥ a, by rw [mulVec_mulVec, hQQ, one_mulVec]⟩
  obtain ⟨β, rfl⟩ : ∃ β, b = V *ᵥ β := ⟨Vᵀ *ᵥ b, by rw [mulVec_mulVec, hVV, one_mulVec]⟩
  have hm : frobSq F = ∑ i, l i ^ 2 := by rw [hFe]; exact frobSq_of_svd hQ hV l
  have hn : frobSq (adjugate F) = ∑ i, k i ^ 2 := by rw [hAe]; exact frobSq_of_svd hV hQ k
  have hAg : ∀ γ, adjugate F *ᵥ (Q *ᵥ γ) = V *ᵥ (diagonal k *ᵥ γ) := fun γ => by
    rw [hAe, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]
  have hAa := hAg α
  have hAb : (adjugate F)ᵀ *ᵥ (V *ᵥ β) = Q *ᵥ (diagonal k *ᵥ β) := by
    rw [hAe, mulVec_mulVec, mulVec_mulVec, transpose_mul, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hFb : F *ᵥ (V *ᵥ β) = Q *ᵥ (diagonal l *ᵥ β) := by
    rw [hFe, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hS := adjSlope_eq hF hc
  rw [hAa, dot_iso hV] at hc
  -- closeness
  have hsum : ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fun x =>
    Fin.sum_univ_three _
  have e0 : k 0 = l 1 * l 2 := by linear_combination l 1 * l 2 * hlk 0 - k 0 * hdet
  have e1 : k 1 = l 0 * l 2 := by linear_combination l 0 * l 2 * hlk 1 - k 1 * hdet
  have e2 : k 2 = l 0 * l 1 := by linear_combination l 0 * l 1 * hlk 2 - k 2 * hdet
  have hmem : (l 0 ^ 2, l 1 ^ 2, l 2 ^ 2) ∈ U := by
    simp only [uF, vF, uu, vv] at hu hv
    rw [abs_lt] at hu hv
    refine hclose _ _ _ (sq_nonneg _) (pow_le_pow_left₀ (hl 0).le h01 2)
      (pow_le_pow_left₀ (hl 1).le h12 2) ?_ ?_ ?_
    · rw [← mul_pow, ← mul_pow, hdet, one_pow]
    · rw [← hsum, ← hm, abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    · have : l 0 ^ 2 * l 1 ^ 2 + l 1 ^ 2 * l 2 ^ 2 + l 0 ^ 2 * l 2 ^ 2 = frobSq (adjugate F) := by
        rw [hn, hsum, e0, e1, e2]; ring
      rw [this, abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have key := hD l k α β hl hlk hdet hmem (by
    rw [← hc]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring)
  -- identify all arguments
  have g1 : ∑ i, (Q *ᵥ α) i ^ 2 = ∑ i, α i ^ 2 := by
    rw [← vec_dot_self, dot_iso hQ, vec_dot_self]
  have g2 : ∑ i, (V *ᵥ β) i ^ 2 = ∑ i, β i ^ 2 := by
    rw [← vec_dot_self, dot_iso hV, vec_dot_self]
  have g3 : frobSq (adjSlope F (Q *ᵥ α) (V *ᵥ β))
      = (∑ i, (k i * α i) ^ 2) * ∑ i, (k i * β i) ^ 2 := by
    have neg : ∀ A : M3, frobSq (-A) = frobSq A := fun A => by simp [frobSq]
    rw [hS, neg, frobSq_vecMulVec, hAa, hAb, ← vec_dot_self, ← vec_dot_self, dot_iso hV,
      dot_iso hQ, vec_dot_self, vec_dot_self]
    simp only [mulVec_diagonal]
  have g4 : ∑ i, ∑ j, F i j * ((Q *ᵥ α) i * (V *ᵥ β) j) = ∑ i, l i * (α i * β i) := by
    rw [sum_mul_rankOne, hFb, dot_iso hQ]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have g5 : 2 * ∑ i, ∑ j, adjugate F i j * adjSlope F (Q *ᵥ α) (V *ᵥ β) i j
      = -2 * ∑ i, k i ^ 3 * (α i * β i) := by
    have : ∑ i, ∑ j, adjugate F i j * adjSlope F (Q *ᵥ α) (V *ᵥ β) i j
        = -((adjugate F *ᵥ (Q *ᵥ α)) ⬝ᵥ (adjugate F *ᵥ ((adjugate F)ᵀ *ᵥ (V *ᵥ β)))) := by
      rw [← sum_mul_rankOne, hS]
      simp only [Matrix.neg_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib]
    rw [this, hAb, hAa]
    rw [hAg, dot_iso hV]
    simp only [dotProduct, mulVec_diagonal]
    rw [mul_neg, neg_mul, neg_inj]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [uF, vF, hm, hn, g1, g2, g3, g4, g5]
  exact key

section line
variable {F : M3} {a b : Fin 3 → ℝ}

lemma det_line (hF : det F = 1) (hc : b ⬝ᵥ (adjugate F *ᵥ a) = 0) (s : ℝ) :
    det (F + s • vecMulVec a b) = 1 := by rw [det_rankOne, hF, hc]; ring

lemma line_add (s t : ℝ) :
    F + s • vecMulVec a b + t • vecMulVec a b = F + (s + t) • vecMulVec a b := by
  rw [add_assoc, ← add_smul]

lemma constraint_line (hF : det F = 1) (hc : b ⬝ᵥ (adjugate F *ᵥ a) = 0) (s : ℝ) :
    b ⬝ᵥ (adjugate (F + s • vecMulVec a b) *ᵥ a) = 0 := by
  have h := det_rankOne (F + s • vecMulVec a b) a b 1
  rw [line_add, det_line hF hc, det_line hF hc] at h
  linarith

lemma adjSlope_line (s : ℝ) : adjSlope (F + s • vecMulVec a b) a b = adjSlope F a b := by
  have h : adjugate (F + s • vecMulVec a b + (1 : ℝ) • vecMulVec a b)
      = adjugate F + (s + 1) • adjSlope F a b := by rw [line_add, adjugate_rankOne]
  rw [one_smul] at h
  rw [adjSlope, h, adjugate_rankOne, add_smul, one_smul]; abel

/-- `W` is convex on admissible rank-one lines. -/
theorem convexOn_W_line {η r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) (hrη : r ≤ η)
    (hD : ∀ (F : M3) (a b : Fin 3 → ℝ), det F = 1 →
      |uF F| < η → |vF F| < η → b ⬝ᵥ (adjugate F *ᵥ a) = 0 →
      0 ≤ D2 (uF F) (vF F) ((∑ i, a i ^ 2) * ∑ j, b j ^ 2) (frobSq (adjSlope F a b))
        (2 * ∑ i, ∑ j, F i j * (a i * b j))
        (2 * ∑ i, ∑ j, adjugate F i j * adjSlope F a b i j))
    (hF : det F = 1) (hc : b ⬝ᵥ (adjugate F *ᵥ a) = 0) :
    ConvexOn ℝ univ (fun s : ℝ =>
      W r (uF (F + s • vecMulVec a b)) (vF (F + s • vecMulVec a b))) := by
  let c : ℝ → ℝ × ℝ := fun s => (uF (F + s • vecMulVec a b), vF (F + s • vecMulVec a b))
  have hq : ∀ c₀ c₁ c₂ : ℝ, Continuous fun s : ℝ => c₀ + s * c₁ + s ^ 2 * c₂ := by
    intro c₀ c₁ c₂; fun_prop
  have hm : Continuous fun s : ℝ => frobSq (F + s • vecMulVec a b) := by
    simp only [frobSq_rankOne]; exact hq _ _ _
  have hn : Continuous fun s : ℝ => frobSq (adjugate (F + s • vecMulVec a b)) := by
    simp only [frobSq_adjugate_rankOne]; exact hq _ _ _
  have hcc : Continuous c :=
    (continuous_const.mul ((hm.sub continuous_const).add (hn.sub continuous_const))).prodMk
      (continuous_const.mul (hm.sub hn))
  have hP : ConvexOn ℝ univ (fun s => P r (c s).1 (c s).2) :=
    convexOn_P r (convexOn_frobSq_rankOne F a b) (convexOn_frobSq_adjugate_rankOne F a b)
  refine convexOn_univ_of_locally_convexOn ((continuous_W hr hr').comp hcc) fun s₀ => ?_
  rcases W_local hr hr' (c s₀) with h | h
  · obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hcc.continuousAt.eventually h)
    rw [Real.ball_eq_Ioo] at hb
    refine ⟨δ, hδ, ?_⟩
    have hG : ConvexOn ℝ (Ioo (s₀ - δ) (s₀ + δ)) (fun s => G (c s).1 (c s).2) := by
      have := convexOn_G_line (frobSq F) (2 * ∑ i, ∑ j, F i j * (a i * b j))
        ((∑ i, a i ^ 2) * ∑ j, b j ^ 2) (frobSq (adjugate F))
        (2 * ∑ i, ∑ j, adjugate F i j * adjSlope F a b i j) (frobSq (adjSlope F a b))
        (s₀ - δ) (s₀ + δ) ?_
      · simpa only [c, uF, vF, frobSq_rankOne, frobSq_adjugate_rankOne] using this
      intro s hs
      have h1 := hD (F + s • vecMulVec a b) a b (det_line hF hc s)
        ((hb s hs).1.trans_le hrη) ((hb s hs).2.trans_le hrη) (constraint_line hF hc s)
      rw [adjSlope_line] at h1
      have p1 : 2 * ∑ i, ∑ j, (F + s • vecMulVec a b) i j * (a i * b j)
          = 2 * ∑ i, ∑ j, F i j * (a i * b j)
            + 2 * s * ((∑ i, a i ^ 2) * ∑ j, b j ^ 2) := by
        simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
          Fin.sum_univ_three]; ring
      have p2 : 2 * ∑ i, ∑ j, adjugate (F + s • vecMulVec a b) i j * adjSlope F a b i j
          = 2 * ∑ i, ∑ j, adjugate F i j * adjSlope F a b i j
            + 2 * s * frobSq (adjSlope F a b) := by
        rw [adjugate_rankOne]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, frobSq,
          Fin.sum_univ_three]; ring
      rw [p1, p2] at h1
      simpa only [uF, vF, frobSq_rankOne, frobSq_adjugate_rankOne] using h1
    refine (hG.sup (hP.subset (subset_univ _) (convex_Ioo _ _))).congr fun s hs => ?_
    exact (W_eq_max (hb s hs).1 (hb s hs).2).symm
  · obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hcc.continuousAt.eventually h)
    rw [Real.ball_eq_Ioo] at hb
    exact ⟨δ, hδ, (hP.subset (subset_univ _) (convex_Ioo _ _)).congr fun s hs => (hb s hs).symm⟩
end line

/-- Rank-one convexity of the energy on determinant one, for all small `r`. -/
theorem N_rankOne_convex : ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ (F : M3) (a b : Fin 3 → ℝ),
    det F = 1 → b ⬝ᵥ (adjugate F *ᵥ a) = 0 →
    ConvexOn ℝ univ (fun s : ℝ => N r (F + s • vecMulVec a b)) := by
  obtain ⟨η, hη, hD⟩ := D2_nonneg
  refine ⟨min η (1 / 10), by positivity, ?_⟩
  intro r hr hr₀ F a b hF hc
  have h1 := convexOn_W_line hr (hr₀.trans (min_le_right _ _)) (hr₀.trans (min_le_left _ _))
    hD hF hc
  have h2 := (convexOn_frobSq_rankOne F a b).add_const (-3)
  exact (h1.add_const 20).sup h2

end Morrey
