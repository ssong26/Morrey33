import Mathlib
import Compressible.Basic
import Compressible.JetE

/-! # The periodic field, its gradient, and averages of its Fourier modes -/

open Matrix MeasureTheory Set

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- The base matrix `diag(1,2,3)`. -/
noncomputable def F0 : M3 := diagonal ![1, 2, 3]

noncomputable def pX (x : E3) : ℝ := 2 * Real.pi * (x 0 + x 1)
noncomputable def pY (x : E3) : ℝ := 2 * Real.pi * (x 1 + x 2)

lemma continuous_pX : Continuous pX := by unfold pX; fun_prop
lemma continuous_pY : Continuous pY := by unfold pY; fun_prop

lemma pX_smul (k : ℕ) (x : E3) : pX ((k : ℝ) • x) = k * pX x := by
  simp [pX]; ring
lemma pY_smul (k : ℕ) (x : E3) : pY ((k : ℝ) • x) = k * pY x := by
  simp [pY]; ring

/-- Nontrivial Fourier modes have zero average. -/
theorem mode_avg (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    ∫ x in cube, Real.cos (m * pX x + n * pY x) = 0 := by
  have hper : Per fun x => Real.cos (m * pX x + n * pY x) := by
    intro x k
    dsimp only
    rw [← Real.cos_add_int_mul_two_pi (m * pX x + n * pY x) (m * (k 0 + k 1) + n * (k 1 + k 2))]
    congr 1; simp only [pX, pY, Pi.add_apply]; push_cast; ring
  by_cases hm : m = 0
  · subst hm
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.resolve_left (by simp)
    refine integral_cube_eq_zero hper ![0, 0, 1 / (2 * n)] fun x => ?_
    rw [← Real.cos_add_pi]
    congr 1
    simp [pY]; field_simp; ring
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    refine integral_cube_eq_zero hper ![1 / (2 * m), 0, 0] fun x => ?_
    rw [← Real.cos_add_pi]
    congr 1
    simp [pX, pY]; field_simp; ring

/-- Cosine polynomials given by lists `(α, m, n)`. -/
noncomputable def TP : List (ℝ × ℤ × ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (α, m, n) :: l, X, Y => α * Real.cos ((m : ℝ) * X + (n : ℝ) * Y) + TP l X Y

def TPok : List (ℝ × ℤ × ℤ) → Prop
  | [] => True
  | (_, m, n) :: l => (m ≠ 0 ∨ n ≠ 0) ∧ TPok l

lemma continuous_TP : ∀ l, Continuous fun x : E3 => TP l (pX x) (pY x)
  | [] => by simp only [TP]; exact continuous_const
  | (α, m, n) :: l => by
    have h1 := continuous_pX
    have h2 := continuous_pY
    have h3 := continuous_TP l
    simp only [TP]
    fun_prop

lemma mode_scaled {k : ℕ} (hk : k ≠ 0) (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    ∫ x in cube, Real.cos ((m : ℝ) * pX ((k : ℝ) • x) + (n : ℝ) * pY ((k : ℝ) • x)) = 0 := by
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk
  have h' : m * (k : ℤ) ≠ 0 ∨ n * (k : ℤ) ≠ 0 := by
    rcases h with h | h
    · exact Or.inl (mul_ne_zero h hk')
    · exact Or.inr (mul_ne_zero h hk')
  have e : (fun x : E3 => Real.cos ((m : ℝ) * pX ((k : ℝ) • x) + (n : ℝ) * pY ((k : ℝ) • x)))
      = fun x => Real.cos (((m * (k : ℤ) : ℤ) : ℝ) * pX x + ((n * (k : ℤ) : ℤ) : ℝ) * pY x) := by
    funext x
    rw [pX_smul, pY_smul]
    congr 1
    push_cast; ring
  rw [e]
  exact mode_avg _ _ h'

/-- Mean zero after every integer rescaling. -/
theorem avg_TP {k : ℕ} (hk : k ≠ 0) : ∀ l, TPok l →
    ∫ x in cube, TP l (pX ((k : ℝ) • x)) (pY ((k : ℝ) • x)) = 0
  | [], _ => by simp [TP]
  | (α, m, n) :: l, h => by
    have h1 : Continuous fun x : E3 => pX ((k : ℝ) • x) :=
      continuous_pX.comp (continuous_const_smul _)
    have h2 : Continuous fun x : E3 => pY ((k : ℝ) • x) :=
      continuous_pY.comp (continuous_const_smul _)
    have ih := avg_TP hk l h.2
    have hmode := mode_scaled hk m n h.1
    have i1 : IntegrableOn (fun x : E3 =>
        α * Real.cos ((m : ℝ) * pX ((k : ℝ) • x) + (n : ℝ) * pY ((k : ℝ) • x))) cube :=
      (show Continuous _ by fun_prop).integrableOn_Icc
    have i2 : IntegrableOn (fun x : E3 => TP l (pX ((k : ℝ) • x)) (pY ((k : ℝ) • x))) cube :=
      ((continuous_TP l).comp (continuous_const_smul (k : ℝ))).integrableOn_Icc
    simp only [TP]
    rw [integral_add i1 i2, ih, integral_const_mul, hmode]
    simp

/-! ### The field -/

noncomputable def fa (w : ℝ × ℝ) : ℝ := Real.cos w.1
noncomputable def fb (w : ℝ × ℝ) : ℝ := Real.cos w.2
noncomputable def fc (w : ℝ × ℝ) : ℝ := Real.cos (w.1 + w.2)
noncomputable def fd (w : ℝ × ℝ) : ℝ := Real.cos (w.1 - w.2)

lemma bd_fa : Bd fun _ => fa := ⟨1, fun _ _ _ => Real.abs_cos_le_one _⟩
lemma bd_fb : Bd fun _ => fb := ⟨1, fun _ _ _ => Real.abs_cos_le_one _⟩
lemma bd_fc : Bd fun _ => fc := ⟨1, fun _ _ _ => Real.abs_cos_le_one _⟩
lemma bd_fd : Bd fun _ => fd := ⟨1, fun _ _ _ => Real.abs_cos_le_one _⟩

noncomputable def c1 : E3 := ![1, -1, 0]
noncomputable def b1 : E3 := ![1, 1, 0]
noncomputable def c2 : E3 := ![0, 1, -1]
noncomputable def b2 : E3 := ![0, 1, 1]
noncomputable def cp : E3 :=
  ![1770827 / 12181545, -(78055259 / 243630900), 5402477 / 36544635]
noncomputable def bp : E3 := ![1, 2, 1]
noncomputable def cm : E3 := ![-(10570 / 1047), -(149 / 2200), -(51152 / 5235)]
noncomputable def bm : E3 := ![1, 0, -1]

/-- A plane wave. -/
noncomputable def wave (c b : E3) (x : E3) : E3 :=
  ((2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * (b ⬝ᵥ x))) • c

lemma hasFDerivAt_wave (c b x : E3) :
    HasFDerivAt (wave c b) (lin (Real.cos (2 * Real.pi * (b ⬝ᵥ x)) • vecMulVec c b)) x := by
  let L : E3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ b)
  have hL : HasFDerivAt (fun x : E3 => b ⬝ᵥ x) L x := L.hasFDerivAt
  have h := (((hL.const_mul (2 * Real.pi)).sin).const_mul ((2 * Real.pi)⁻¹)).smul_const c
  refine h.congr_fderiv ?_
  ext y i
  have hp := Real.pi_ne_zero
  have e : (vecMulVec c b *ᵥ y) i = (b ⬝ᵥ y) * c i := by
    simp [mulVec, dotProduct, vecMulVec_apply, Fin.sum_univ_three]; ring
  have hLy : L y = b ⬝ᵥ y := rfl
  simp [smul_mulVec, e, hLy]
  field_simp

lemma contDiff_wave (c b : E3) : ContDiff ℝ (⊤ : ℕ∞) (wave c b) := by
  have : ContDiff ℝ (⊤ : ℕ∞) fun x : E3 => b ⬝ᵥ x := by
    unfold dotProduct; fun_prop
  unfold wave
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul this))).smul contDiff_const

lemma wave_bound (c b x : E3) (i : Fin 3) : |wave c b x i| ≤ |c i| := by
  have h1 : |(2 * Real.pi)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have h2 := Real.abs_sin_le_one (2 * Real.pi * (b ⬝ᵥ x))
  simp only [wave, Pi.smul_apply, smul_eq_mul, abs_mul]
  rw [← abs_mul, abs_mul]
  calc _ ≤ 1 * 1 * |c i| := by gcongr
    _ = _ := by ring

/-- The periodic field. -/
noncomputable def ψ (ε : ℝ) (x : E3) : E3 :=
  (ε • wave c1 b1 x + ε • wave c2 b2 x) + (ε ^ 2 • wave cp bp x + ε ^ 2 • wave cm bm x)

/-- Its gradient as a function of `ε` and of the phases. -/
noncomputable def GF (ε : ℝ) (w : ℝ × ℝ) : M3 :=
  (ε • (fa w • vecMulVec c1 b1) + ε • (fb w • vecMulVec c2 b2))
    + (ε ^ 2 • (fc w • vecMulVec cp bp) + ε ^ 2 • (fd w • vecMulVec cm bm))

lemma lin_add (A B : M3) : lin (A + B) = lin A + lin B := by ext x i; simp [add_mulVec]
lemma lin_smul (s : ℝ) (A : M3) : lin (s • A) = s • lin A := by ext x i; simp [smul_mulVec]

theorem grad_ψ (ε : ℝ) (x : E3) : grad (ψ ε) x = GF ε (pX x, pY x) := by
  refine grad_of_hasFDerivAt ?_
  have h := (((hasFDerivAt_wave c1 b1 x).const_smul ε).add
    ((hasFDerivAt_wave c2 b2 x).const_smul ε)).add
    (((hasFDerivAt_wave cp bp x).const_smul (ε ^ 2)).add
      ((hasFDerivAt_wave cm bm x).const_smul (ε ^ 2)))
  refine h.congr_fderiv ?_
  have e1 : 2 * Real.pi * (b1 ⬝ᵥ x) = pX x := by
    simp [b1, pX, dotProduct, Fin.sum_univ_three]
  have e2 : 2 * Real.pi * (b2 ⬝ᵥ x) = pY x := by
    simp [b2, pY, dotProduct, Fin.sum_univ_three]
  have e3 : 2 * Real.pi * (bp ⬝ᵥ x) = pX x + pY x := by
    simp [bp, pX, pY, dotProduct, Fin.sum_univ_three]; ring
  have e4 : 2 * Real.pi * (bm ⬝ᵥ x) = pX x - pY x := by
    simp [bm, pX, pY, dotProduct, Fin.sum_univ_three]; ring
  rw [e1, e2, e3, e4]
  simp only [GF, lin_add, lin_smul, fa, fb, fc, fd]

theorem contDiff_ψ (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ψ ε) := by
  have h := contDiff_wave
  exact (((h c1 b1).const_smul ε).add ((h c2 b2).const_smul ε)).add
    (((h cp bp).const_smul (ε ^ 2)).add ((h cm bm).const_smul (ε ^ 2)))

lemma ψ_bound (ε : ℝ) : ∃ M, 0 ≤ M ∧ ∀ x i, |ψ ε x i| ≤ M := by
  refine ⟨∑ i, (|ε| * |c1 i| + |ε| * |c2 i| + (|ε ^ 2| * |cp i| + |ε ^ 2| * |cm i|)),
    by positivity, fun x i => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (|ε| * |c1 i| + |ε| * |c2 i|
    + (|ε ^ 2| * |cp i| + |ε ^ 2| * |cm i|))) (fun i _ => by positivity) (Finset.mem_univ i))
  simp only [ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have t : ∀ (s : ℝ) (c b : E3), |s * wave c b x i| ≤ |s| * |c i| := fun s c b => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (wave_bound c b x i) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (t _ _ _) (t _ _ _)))
    ((abs_add_le _ _).trans (add_le_add (t _ _ _) (t _ _ _))))

end Morrey
