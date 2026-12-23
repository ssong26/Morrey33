import Mathlib
import Compressible.Field

/-! # Cutting off a periodic field: compactly supported competitors for a continuous energy -/

open Matrix MeasureTheory Set Filter Topology Metric

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- `φ ∈ C_c^∞((0,1)³; ℝ³)`. -/
def TestField (φ : E3 → E3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ {x | ∀ i, 0 < x i ∧ x i < 1}

lemma continuous_grad {φ : E3 → E3} (h : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (grad φ) := by
  have h1 : Continuous (fderiv ℝ φ) := h.continuous_fderiv (by simp)
  exact continuous_matrix fun i j => (continuous_apply i).comp (h1.clm_apply continuous_const)

/-- Gradient of `y ↦ (k⁻¹ θ(y)) ψ(k y)`. -/
lemma grad_cut {θ : E3 → ℝ} {ψ : E3 → E3} (cθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {k : ℝ} (hk : k ≠ 0) (x : E3) (i j : Fin 3) :
    grad (fun y => (k⁻¹ * θ y) • ψ (k • y)) x i j =
      θ x * grad ψ (k • x) i j + k⁻¹ * (fderiv ℝ θ x (Pi.single j 1) * ψ (k • x) i) := by
  have h1 := ((cθ.differentiable (by simp) x).hasFDerivAt).const_mul k⁻¹
  have h2 := ((cψ.differentiable (by simp) (k • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).const_smul k)
  have h := (h1.smul h2).fderiv
  have e : fderiv ℝ (fun y => (k⁻¹ * θ y) • ψ (k • y)) x = _ := h
  simp only [grad]
  rw [e]
  simp
  field_simp

theorem cutoff {f : M3 → ℝ} (hf : Continuous f) (A : M3) {ψ : E3 → E3}
    (cψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {M ρ' ρ c : ℝ} (hM : ∀ x i, |ψ x i| ≤ M) (hM0 : 0 ≤ M)
    (hρ0 : 0 ≤ ρ') (hρ' : ∀ x i j, |grad ψ x i j| ≤ ρ') (hρ : ρ' < ρ) {T : E3 → ℝ}
    (cT : Continuous T) (hc : c < f A) (hb : ∀ x, f (A + grad ψ x) ≤ c + T x)
    (hT : ∀ k : ℕ, k ≠ 0 → ∫ x in cube, T ((k : ℝ) • x) = 0) :
    ∃ φ, TestField φ ∧ (∀ x i j, |grad φ x i j| < ρ) ∧
      IntegrableOn (fun x => f (A + grad φ x)) cube ∧
      ∫ x in cube, f (A + grad φ x) < f A := by
  -- bound on `f` for the relevant arguments
  obtain ⟨B, hB, hfB⟩ := exists_bound_entries (f := fun G => |f (A + G)|)
    (hf.comp (continuous_const.add continuous_id)).abs ρ
  let δ := min (1 / 16) ((f A - c) / (48 * B))
  have hgap : 0 < f A - c := by linarith
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 16 := min_le_left _ _
  have hδB : 2 * B * (6 * δ) ≤ (f A - c) / 4 := by
    have h : δ ≤ (f A - c) / (48 * B) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  let m : E3 := fun _ => 1 / 2
  let θ : ContDiffBump m := ⟨1 / 2 - δ, 1 / 2 - δ / 2, by linarith, by linarith⟩
  have cθ : ContDiff ℝ (⊤ : ℕ∞) θ := θ.contDiff
  have hts : tsupport θ = closedBall m (1 / 2 - δ / 2) := θ.tsupport_eq
  -- bound on the gradient of the cut-off
  obtain ⟨L, hL0, hL⟩ : ∃ L, 0 ≤ L ∧ ∀ x j, |fderiv ℝ θ x (Pi.single j 1)| ≤ L := by
    have hc1 : Continuous (fderiv ℝ θ) := cθ.continuous_fderiv (by simp)
    obtain ⟨L, hL⟩ := hc1.bounded_above_of_compact_support
      (θ.hasCompactSupport.fderiv (𝕜 := ℝ))
    refine ⟨L, (norm_nonneg _).trans (hL 0), fun x j => ?_⟩
    refine ((fderiv ℝ θ x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
      (hL x))
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
    rcases eq_or_ne l j with rfl | h
    · rw [Pi.single_eq_same, norm_one]
    · rw [Pi.single_eq_of_ne h, norm_zero]; exact zero_le_one
  obtain ⟨n, hn⟩ := exists_nat_gt (L * M / (ρ - ρ'))
  let k := n + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero n
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.succ_pos n
  have hkL : (k : ℝ)⁻¹ * (L * M) < ρ - ρ' := by
    have h1 : (k : ℝ) = n + 1 := by simp [k]
    have h2 : L * M < n * (ρ - ρ') := by rwa [div_lt_iff₀ (by linarith)] at hn
    rw [inv_mul_lt_iff₀ hk0, h1]
    nlinarith
  let φ : E3 → E3 := fun y => ((k : ℝ)⁻¹ * θ y) • ψ ((k : ℝ) • y)
  have cφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (contDiff_const.mul cθ).smul (cψ.comp (contDiff_const_smul _))
  have hsupp : Function.support φ ⊆ Function.support θ := by
    intro x hx h0
    apply hx
    change ((k : ℝ)⁻¹ * θ x) • ψ ((k : ℝ) • x) = 0
    have h0' : (θ : E3 → ℝ) x = 0 := h0
    rw [h0', mul_zero, zero_smul]
  have htsub : tsupport φ ⊆ tsupport θ := closure_mono hsupp
  have hcs : HasCompactSupport φ :=
    θ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htsub
  have hentry : ∀ x i j, |grad φ x i j| < ρ := by
    intro x i j
    rw [grad_cut cθ cψ hk0.ne']
    have t0 : 0 ≤ θ x := θ.nonneg
    have t1 : θ x ≤ 1 := θ.le_one
    calc _ ≤ |θ x * grad ψ ((k : ℝ) • x) i j|
          + |(k : ℝ)⁻¹ * (fderiv ℝ θ x (Pi.single j 1) * ψ ((k : ℝ) • x) i)| := abs_add_le _ _
      _ ≤ 1 * ρ' + (k : ℝ)⁻¹ * (L * M) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg t0, abs_of_pos (inv_pos.2 hk0)]
          gcongr
          · exact hρ' _ _ _
          · exact hL _ _
          · exact hM _ _
      _ < ρ := by linarith
  have hin : ∀ x ∈ ball m (1 / 2 - δ), grad φ x = grad ψ ((k : ℝ) • x) := by
    intro x hx
    have h1 : (θ : E3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact θ.one_of_mem_closedBall (ball_subset_closedBall hy)
    ext i j
    rw [grad_cut cθ cψ hk0.ne', h1.fderiv_eq, h1.self_of_nhds]
    simp
  let D : Set E3 := (ball m (1 / 2 - δ))ᶜ
  have hDm : MeasurableSet D := measurableSet_ball.compl
  have hlow : ∀ y, -B ≤ c + T y := fun y => by
    have h1 := hfB (grad ψ y) (fun i j => (hρ' y i j).trans hρ.le)
    linarith [(abs_le.1 h1).1, hb y]
  have hpt : ∀ x, f (A + grad φ x) ≤ (c + T ((k : ℝ) • x)) + D.indicator (fun _ => 2 * B) x := by
    intro x
    by_cases hx : x ∈ ball m (1 / 2 - δ)
    · rw [indicator_of_notMem (show x ∉ D from fun h => h hx), add_zero, hin x hx]
      exact hb _
    · rw [indicator_of_mem (show x ∈ D from hx)]
      have h1 := hfB (grad φ x) (fun i j => (hentry x i j).le)
      linarith [(abs_le.1 h1).2, hlow ((k : ℝ) • x)]
  have hcont : Continuous fun x => f (A + grad φ x) :=
    hf.comp (continuous_const.add (continuous_grad cφ))
  have cTk : Continuous fun x : E3 => T ((k : ℝ) • x) := cT.comp (continuous_const_smul _)
  have iT : IntegrableOn (fun x : E3 => T ((k : ℝ) • x)) cube := cTk.integrableOn_Icc
  have ic : ∀ a : ℝ, IntegrableOn (fun _ : E3 => a) cube := fun a =>
    continuous_const.integrableOn_Icc
  have icT : IntegrableOn (fun x : E3 => c + T ((k : ℝ) • x)) cube := (ic c).add iT
  have iD : IntegrableOn (D.indicator fun _ : E3 => 2 * B) cube := (ic (2 * B)).indicator hDm
  have hsub : ball m (1 / 2 - δ) ⊆ cube := by
    intro x hx
    rw [mem_ball, dist_pi_lt_iff (by linarith)] at hx
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · have := abs_lt.1 (hx i)
      simp only [m] at this
      simp only [Pi.zero_apply, Pi.one_apply]
      linarith [this.1, this.2]
  have hvol : volume.real (cube ∩ D) ≤ 6 * δ := by
    have e : cube ∩ D = cube \ ball m (1 / 2 - δ) := rfl
    have v1 : volume.real cube = 1 := by rw [measureReal_def, volume_cube]; simp
    have v2 : volume.real (ball m (1 / 2 - δ)) = (1 - 2 * δ) ^ 3 := by
      rw [measureReal_def, Real.volume_pi_ball _ (by linarith),
        ENNReal.toReal_ofReal (by have : 0 ≤ 1 / 2 - δ := by linarith
                                  positivity)]
      simp only [Fintype.card_fin]; ring
    rw [e, measureReal_diff hsub measurableSet_ball (by rw [volume_cube]; simp), v1, v2]
    nlinarith [sq_nonneg δ, mul_nonneg hδ.le (sq_nonneg δ)]
  have hle : ∫ x in cube, f (A + grad φ x) ≤ c + 2 * B * (6 * δ) := by
    calc ∫ x in cube, f (A + grad φ x)
        ≤ ∫ x in cube, ((c + T ((k : ℝ) • x)) + D.indicator (fun _ => 2 * B) x) :=
          setIntegral_mono hcont.integrableOn_Icc (icT.add iD) hpt
      _ = c + volume.real (cube ∩ D) * (2 * B) := by
          rw [integral_add icT iD, integral_add (ic c) iT, hT k hk, setIntegral_indicator hDm,
            setIntegral_const, setIntegral_const, measureReal_def, volume_cube]
          simp
      _ ≤ _ := by nlinarith
  refine ⟨φ, ⟨cφ, hcs, fun x hx i => ?_⟩, hentry, hcont.integrableOn_Icc, by linarith⟩
  have hx := htsub hx
  rw [hts, mem_closedBall, dist_pi_le_iff (by linarith)] at hx
  have := abs_le.1 (hx i)
  simp only [m] at this
  constructor <;> linarith [this.1, this.2]

end Morrey
