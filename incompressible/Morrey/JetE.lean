import Mathlib

/-! # Fourth-order expansions in `ε` with uniformly bounded coefficients and remainder -/

namespace Morrey

variable {Ω : Type*}

/-- Uniform boundedness for `|ε| ≤ 1`. -/
def Bd (R : ℝ → Ω → ℝ) : Prop := ∃ C, ∀ ε ω, |ε| ≤ 1 → |R ε ω| ≤ C

lemma Bd.add {f g : ℝ → Ω → ℝ} (hf : Bd f) (hg : Bd g) : Bd fun ε ω => f ε ω + g ε ω := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun ε ω h => (abs_add_le _ _).trans (add_le_add (hC ε ω h) (hD ε ω h))⟩

lemma Bd.mul {f g : ℝ → Ω → ℝ} (hf : Bd f) (hg : Bd g) : Bd fun ε ω => f ε ω * g ε ω := by
  obtain ⟨C, hC⟩ := hf; obtain ⟨D, hD⟩ := hg
  refine ⟨C * D, fun ε ω h => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC ε ω h) (hD ε ω h) (abs_nonneg _) ((abs_nonneg _).trans (hC ε ω h))

lemma Bd.eps : Bd fun (ε : ℝ) (_ : Ω) => ε := ⟨1, fun _ _ h => h⟩

lemma Bd.const (c : ℝ) : Bd fun (_ : ℝ) (_ : Ω) => c := ⟨|c|, fun _ _ _ => le_rfl⟩

lemma Bd.epow (n : ℕ) : Bd fun (ε : ℝ) (_ : Ω) => ε ^ n :=
  ⟨1, fun ε _ h => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h⟩

/-- `f = f₀ + ε f₁ + ε² f₂ + ε³ f₃ + ε⁴ f₄ + ε⁵ R`, everything bounded. -/
def JE (f : ℝ → Ω → ℝ) (f₀ f₁ f₂ f₃ f₄ : Ω → ℝ) : Prop :=
  (Bd fun _ => f₀) ∧ (Bd fun _ => f₁) ∧ (Bd fun _ => f₂) ∧ (Bd fun _ => f₃) ∧ (Bd fun _ => f₄) ∧
  ∃ R : ℝ → Ω → ℝ, Bd R ∧ ∀ ε ω, f ε ω = f₀ ω + ε * f₁ ω + ε ^ 2 * f₂ ω + ε ^ 3 * f₃ ω
    + ε ^ 4 * f₄ ω + ε ^ 5 * R ε ω

namespace JE
variable {f g : ℝ → Ω → ℝ} {f₀ f₁ f₂ f₃ f₄ g₀ g₁ g₂ g₃ g₄ : Ω → ℝ}

lemma const (c : ℝ) : JE (fun _ (_ : Ω) => c) (fun _ => c) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) :=
  ⟨Bd.const c, Bd.const 0, Bd.const 0, Bd.const 0, Bd.const 0, fun _ _ => 0, Bd.const 0,
    fun ε ω => by ring⟩

lemma add (hf : JE f f₀ f₁ f₂ f₃ f₄) (hg : JE g g₀ g₁ g₂ g₃ g₄) :
    JE (fun ε ω => f ε ω + g ε ω) (fun ω => f₀ ω + g₀ ω) (fun ω => f₁ ω + g₁ ω)
      (fun ω => f₂ ω + g₂ ω) (fun ω => f₃ ω + g₃ ω) (fun ω => f₄ ω + g₄ ω) := by
  obtain ⟨a0, a1, a2, a3, a4, R, hR, h⟩ := hf
  obtain ⟨b0, b1, b2, b3, b4, R', hR', h'⟩ := hg
  exact ⟨a0.add b0, a1.add b1, a2.add b2, a3.add b3, a4.add b4, fun ε ω => R ε ω + R' ε ω,
    hR.add hR', fun ε ω => by simp only [h, h']; ring⟩

lemma mul (hf : JE f f₀ f₁ f₂ f₃ f₄) (hg : JE g g₀ g₁ g₂ g₃ g₄) :
    JE (fun ε ω => f ε ω * g ε ω) (fun ω => f₀ ω * g₀ ω) (fun ω => f₀ ω * g₁ ω + f₁ ω * g₀ ω)
      (fun ω => f₀ ω * g₂ ω + f₁ ω * g₁ ω + f₂ ω * g₀ ω)
      (fun ω => f₀ ω * g₃ ω + f₁ ω * g₂ ω + f₂ ω * g₁ ω + f₃ ω * g₀ ω)
      (fun ω => f₀ ω * g₄ ω + f₁ ω * g₃ ω + f₂ ω * g₂ ω + f₃ ω * g₁ ω + f₄ ω * g₀ ω) := by
  obtain ⟨a0, a1, a2, a3, a4, R, hR, h⟩ := hf
  obtain ⟨b0, b1, b2, b3, b4, R', hR', h'⟩ := hg
  have e := fun n => Bd.epow (Ω := Ω) n
  have bg : Bd g := by
    have : g = fun ε ω => g₀ ω + ε ^ 1 * g₁ ω + ε ^ 2 * g₂ ω + ε ^ 3 * g₃ ω + ε ^ 4 * g₄ ω
        + ε ^ 5 * R' ε ω := by funext ε ω; rw [h', pow_one]
    rw [this]
    exact ((((b0.add ((e 1).mul b1)).add ((e 2).mul b2)).add ((e 3).mul b3)).add
      ((e 4).mul b4)).add ((e 5).mul hR')
  have bf : Bd fun ε ω => f₀ ω + ε ^ 1 * f₁ ω + ε ^ 2 * f₂ ω + ε ^ 3 * f₃ ω + ε ^ 4 * f₄ ω :=
    (((a0.add ((e 1).mul a1)).add ((e 2).mul a2)).add ((e 3).mul a3)).add ((e 4).mul a4)
  refine ⟨a0.mul b0, (a0.mul b1).add (a1.mul b0), ((a0.mul b2).add (a1.mul b1)).add (a2.mul b0),
    (((a0.mul b3).add (a1.mul b2)).add (a2.mul b1)).add (a3.mul b0),
    ((((a0.mul b4).add (a1.mul b3)).add (a2.mul b2)).add (a3.mul b1)).add (a4.mul b0),
    fun ε ω => (((f₁ ω * g₄ ω + f₂ ω * g₃ ω) + (f₃ ω * g₂ ω + f₄ ω * g₁ ω))
      + ε ^ 1 * ((f₂ ω * g₄ ω + f₃ ω * g₃ ω) + f₄ ω * g₂ ω))
      + (ε ^ 2 * (f₃ ω * g₄ ω + f₄ ω * g₃ ω) + ε ^ 3 * (f₄ ω * g₄ ω))
      + (R ε ω * g ε ω
        + (f₀ ω + ε ^ 1 * f₁ ω + ε ^ 2 * f₂ ω + ε ^ 3 * f₃ ω + ε ^ 4 * f₄ ω) * R' ε ω), ?_, ?_⟩
  · exact ((((a1.mul b4).add (a2.mul b3)).add ((a3.mul b2).add (a4.mul b1))).add
      ((e 1).mul (((a2.mul b4).add (a3.mul b3)).add (a4.mul b2)))).add
      (((e 2).mul ((a3.mul b4).add (a4.mul b3))).add ((e 3).mul (a4.mul b4))) |>.add
      ((hR.mul bg).add (bf.mul hR'))
  · intro ε ω
    simp only [h, h']; ring

lemma congr (hf : JE f f₀ f₁ f₂ f₃ f₄) (h : ∀ ε ω, f ε ω = g ε ω) (h0 : ∀ ω, f₀ ω = g₀ ω)
    (h1 : ∀ ω, f₁ ω = g₁ ω) (h2 : ∀ ω, f₂ ω = g₂ ω) (h3 : ∀ ω, f₃ ω = g₃ ω)
    (h4 : ∀ ω, f₄ ω = g₄ ω) : JE g g₀ g₁ g₂ g₃ g₄ := by
  obtain rfl : f = g := by funext ε ω; exact h ε ω
  obtain rfl := funext h0
  obtain rfl := funext h1
  obtain rfl := funext h2
  obtain rfl := funext h3
  obtain rfl := funext h4
  exact hf

/-- Uniform remainder estimate. -/
lemma remainder (hf : JE f f₀ f₁ f₂ f₃ f₄) : ∃ C, 0 ≤ C ∧ ∀ ε ω, |ε| ≤ 1 →
    |f ε ω - (f₀ ω + ε * f₁ ω + ε ^ 2 * f₂ ω + ε ^ 3 * f₃ ω + ε ^ 4 * f₄ ω)| ≤ C * |ε| ^ 5 := by
  obtain ⟨-, -, -, -, -, R, ⟨C, hC⟩, h⟩ := hf
  refine ⟨|C|, abs_nonneg _, fun ε ω hε => ?_⟩
  rw [h, add_sub_cancel_left, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC ε ω hε).trans (le_abs_self C)) (by positivity)

/-- If the zeroth coefficient vanishes, `|f| ≤ C|ε|`. -/
lemma small (hf : JE f (fun _ => 0) f₁ f₂ f₃ f₄) : ∃ C, 0 ≤ C ∧ ∀ ε ω, |ε| ≤ 1 →
    |f ε ω| ≤ C * |ε| := by
  obtain ⟨-, a1, a2, a3, a4, R, hR, h⟩ := hf
  have e := fun n => Bd.epow (Ω := Ω) n
  obtain ⟨C, hC⟩ := (((a1.add ((e 1).mul a2)).add ((e 2).mul a3)).add ((e 3).mul a4)).add
    ((e 4).mul hR)
  refine ⟨|C|, abs_nonneg _, fun ε ω hε => ?_⟩
  have : f ε ω = (f₁ ω + ε ^ 1 * f₂ ω + ε ^ 2 * f₃ ω + ε ^ 3 * f₄ ω + ε ^ 4 * R ε ω) * ε := by
    rw [h]; ring
  rw [this, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC ε ω hε).trans (le_abs_self C)) (abs_nonneg _)

end JE
end Morrey
