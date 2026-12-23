import Mathlib
import Morrey.RankOne

/-! # Singular value decomposition with ordered stretches, and closeness to the base point -/

open Matrix

namespace Morrey

/-- Sorted spectral decomposition of `FᵀF`. -/
theorem exists_sorted_spectral (F : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ (V : Matrix (Fin 3) (Fin 3) ℝ) (μ : Fin 3 → ℝ), Vᵀ * V = 1 ∧ Monotone μ ∧
      Vᵀ * (Fᵀ * F) * V = diagonal μ := by
  have hH : (Fᵀ * F).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self F
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU : Uᵀ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hH.eigenvectorUnitary.2
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hS : Fᵀ * F = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  have hD : Uᵀ * (Fᵀ * F) * U = diagonal hH.eigenvalues := by
    calc Uᵀ * (Fᵀ * F) * U
        = Uᵀ * (U * diagonal hH.eigenvalues * Uᵀ) * U := congrArg (fun X => Uᵀ * X * U) hS
      _ = (Uᵀ * U) * diagonal hH.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp
  let σ := Tuple.sort hH.eigenvalues
  refine ⟨U.submatrix id σ, hH.eigenvalues ∘ σ, ?_, Tuple.monotone_sort _, ?_⟩
  · have : (U.submatrix id σ)ᵀ * U.submatrix id σ = (Uᵀ * U).submatrix σ σ := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, hU]; simp
  · have : (U.submatrix id σ)ᵀ * (Fᵀ * F) * U.submatrix id σ
        = (Uᵀ * (Fᵀ * F) * U).submatrix σ σ := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, hD]
    ext i j
    simp [diagonal_apply]

/-- The ordered squared stretches are determined by the invariants at the base point. -/
theorem stretches_unique {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : a + b + c = 273 / 16) (h2 : a * b + b * c + a * c = 273 / 16) (h3 : a * b * c = 1) :
    a = 1 / 16 ∧ b = 1 ∧ c = 16 := by
  have root : ∀ t, (t = a ∨ t = b ∨ t = c) → t = 1 / 16 ∨ t = 1 ∨ t = 16 := by
    intro t ht
    have h : (t - a) * ((t - b) * (t - c)) = 0 := by
      rcases ht with rfl | rfl | rfl <;> simp
    have : (t - 1 / 16) * ((t - 1) * (t - 16)) = 0 := by
      linear_combination h + t ^ 2 * h1 - t * h2 + h3
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · rcases mul_eq_zero.1 h with h | h
      · right; left; linarith
      · right; right; linarith
  rcases root a (by simp) with rfl | rfl | rfl <;> rcases root b (by simp) with rfl | rfl | rfl <;>
    rcases root c (by simp) with rfl | rfl | rfl <;> norm_num at *

/-- Closeness: small deviation of the invariants forces the ordered squared stretches to be
near `(1/16, 1, 16)`. -/
theorem stretches_close (U : Set (ℝ × ℝ × ℝ)) (hU : IsOpen U)
    (h0 : ((1 / 16 : ℝ), (1 : ℝ), (16 : ℝ)) ∈ U) :
    ∃ η > 0, ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → a * b * c = 1 →
      |a + b + c - 273 / 16| < η → |a * b + b * c + a * c - 273 / 16| < η → (a, b, c) ∈ U := by
  let f : ℝ × ℝ × ℝ → ℝ := fun w =>
    |w.1 + w.2.1 + w.2.2 - 273 / 16| + |w.1 * w.2.1 + w.2.1 * w.2.2 + w.1 * w.2.2 - 273 / 16|
  have hf : Continuous f := by fun_prop
  let K : Set (ℝ × ℝ × ℝ) := (Set.Icc 0 19 ×ˢ Set.Icc 0 19 ×ˢ Set.Icc 0 19) ∩
    ({w | w.1 ≤ w.2.1} ∩ {w | w.2.1 ≤ w.2.2} ∩ {w | w.1 * w.2.1 * w.2.2 = 1}) ∩ Uᶜ
  have hK : IsCompact K := by
    refine ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_).inter_right
      hU.isClosed_compl
    exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have hpos : ∀ w ∈ K, 0 < f w := by
    rintro ⟨a, b, c⟩ ⟨⟨-, ⟨hab, hbc⟩, h3⟩, hn⟩
    simp only [Set.mem_ofPred_eq] at hab hbc h3
    by_contra hle
    have e1 := abs_nonneg (a + b + c - 273 / 16)
    have e2 := abs_nonneg (a * b + b * c + a * c - 273 / 16)
    have hle' : |a + b + c - 273 / 16| + |a * b + b * c + a * c - 273 / 16| ≤ 0 := not_lt.1 hle
    have z1 : a + b + c - 273 / 16 = 0 := abs_eq_zero.1 (by linarith)
    have z2 : a * b + b * c + a * c - 273 / 16 = 0 := abs_eq_zero.1 (by linarith)
    obtain ⟨rfl, rfl, rfl⟩ :=
      stretches_unique hab hbc (by linarith) (by linarith) h3
    exact hn h0
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ w ∈ K, m ≤ f w := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn h hf.continuousOn
      exact ⟨f w, hpos w hw, fun w' hw' => hmin hw'⟩
  refine ⟨min 1 (m / 2), by positivity, fun a b c ha hab hbc h3 h1 h2 => ?_⟩
  by_contra hn
  obtain ⟨h11, h12⟩ := lt_min_iff.1 h1
  obtain ⟨-, h22⟩ := lt_min_iff.1 h2
  have := abs_lt.1 h11
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hw : (a, b, c) ∈ K :=
    ⟨⟨⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩, ⟨hc, by linarith⟩⟩, ⟨hab, hbc⟩, h3⟩, hn⟩
  have h := hmK _ hw
  have : f (a, b, c) = |a + b + c - 273 / 16| + |a * b + b * c + a * c - 273 / 16| := rfl
  linarith

end Morrey
