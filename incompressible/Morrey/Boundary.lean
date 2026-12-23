import Mathlib
import Morrey.Cut
import Morrey.EnergyBound

/-! # Fixed (affine) boundary values: a compactly supported isochoric competitor -/

open Matrix MeasureTheory Set Filter Topology Metric

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- `x ↦ b·x` as a continuous linear form. -/
noncomputable def form (b : E3) : E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ b)

@[simp] lemma form_apply (b x : E3) : form b x = b ⬝ᵥ x := rfl

/-- The shear with frequency `4πk` is the rescaled periodic shear. -/
lemma rescaled_shear (c b : E3) (s : ℝ) {k : ℕ} (hk : k ≠ 0) (y : E3) :
    y + h1 s (4 * Real.pi * k) (form b y) • c = (k : ℝ)⁻¹ • shear c b s ((k : ℝ) • y) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hp := Real.pi_ne_zero
  have e : 4 * Real.pi * (b ⬝ᵥ ((k : ℝ) • y)) = 4 * Real.pi * k * (b ⬝ᵥ y) := by
    rw [dotProduct_smul, smul_eq_mul]; ring
  rw [shear, e, smul_add, smul_smul, inv_mul_cancel₀ hk', one_smul, smul_smul, h1, form_apply]
  congr 2
  field_simp

/-- Continuous functions are bounded above on matrices with bounded entries. -/
lemma exists_bound_entries {f : M3 → ℝ} (hf : Continuous f) (M : ℝ) :
    ∃ B, 1 ≤ B ∧ ∀ A : M3, (∀ i j, |A i j| ≤ M) → f A ≤ B := by
  have hK : IsCompact (Set.pi univ fun _ : Fin 3 => Set.pi univ fun _ : Fin 3 => Icc (-M) M) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := fun A : Fin 3 → Fin 3 → ℝ => f A) hf.continuousOn
  refine ⟨max B 1, le_max_right _ _, fun A hA => le_max_of_le_left ?_⟩
  exact hB ⟨A, fun i _ j _ => abs_le.1 (hA i j), rfl⟩

/-- Item 4: a smooth isochoric map equal to `F₀ x` outside a compact subset of the open unit cube,
with strictly smaller energy. -/
theorem boundary_energy_lt {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10) :
    ∃ u : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) u ∧
      (∃ K : Set E3, IsCompact K ∧ (∀ x ∈ K, ∀ i, 0 < x i ∧ x i < 1) ∧
        ∀ x, x ∉ K → u x = F0 *ᵥ x) ∧
      (∀ x, det (grad u x) = 1) ∧
      IntegrableOn (fun x => N r (grad u x)) cube ∧
      ∫ x in cube, N r (grad u x) < N r F0 := by
  obtain ⟨ε, c, T, hc, cT, hbound, hmean⟩ := energy_bound hr
  -- the three cut-off shears; the Lipschitz constants do not depend on the cut-off
  obtain ⟨C₁, hC₁, H₁⟩ := exists_cutShear (form b1) c1 ![2, 0, 0] ε
    (by simp [b1, c1, dotProduct, Fin.sum_univ_three])
    (by simp [b1, dotProduct, Fin.sum_univ_three])
  obtain ⟨C₄, hC₄, H₄⟩ := exists_cutShear (form b4) c4 ![2, 0, 0] (ε ^ 2)
    (by simp [b4, c4, dotProduct, Fin.sum_univ_three]; norm_num)
    (by simp [b4, dotProduct, Fin.sum_univ_three])
  obtain ⟨C₂, hC₂, H₂⟩ := exists_cutShear (form b2) c2 ![0, 1, 0] ε
    (by simp [b2, c2, dotProduct, Fin.sum_univ_three])
    (by simp [b2, dotProduct, Fin.sum_univ_three])
  let M := ‖lin F0‖ * (C₁ * (C₄ * C₂))
  have hM : 0 ≤ M := by positivity
  obtain ⟨B, hB, hNB⟩ := exists_bound_entries (continuous_N hr hr') M
  -- width of the boundary layer
  let δ := min (1 / 16) ((20 - c) / (24 * B))
  have h20 : 0 < 20 - c := by linarith
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 16 := min_le_left _ _
  have hδB : B * (12 * δ) ≤ (20 - c) / 2 := by
    have h : δ ≤ (20 - c) / (24 * B) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  let m : E3 := fun _ => 1 / 2
  let θ : ContDiffBump m := ⟨1 / 2 - δ, 1 / 2 - δ / 2, by linarith, by linarith⟩
  have cθ : ContDiff ℝ (⊤ : ℕ∞) θ := θ.contDiff
  have h01 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := fun x => ⟨θ.nonneg, θ.le_one⟩
  have hts : tsupport θ = closedBall m (1 / 2 - δ / 2) := θ.tsupport_eq
  have hone : ∀ x ∈ ball m (1 / 2 - δ), (θ : E3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact θ.one_of_mem_closedBall (ball_subset_closedBall hy)
  obtain ⟨κ₁, K₁⟩ := H₁ θ cθ θ.hasCompactSupport h01 (δ / 2) (by positivity)
  obtain ⟨κ₄, K₄⟩ := H₄ θ cθ θ.hasCompactSupport h01 (δ / 2) (by positivity)
  obtain ⟨κ₂, K₂⟩ := H₂ θ cθ θ.hasCompactSupport h01 (δ / 2) (by positivity)
  -- the frequency
  obtain ⟨n, hn⟩ := exists_nat_ge (max κ₁ (max κ₄ κ₂))
  let k := n + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero n
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hkn : (n : ℝ) ≤ 4 * Real.pi * k := by
    have h1 : (k : ℝ) = n + 1 := by simp [k]
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 := Real.pi_gt_three
    rw [h1]; nlinarith
  obtain ⟨Φ₁, s₁, d₁, l₁, m₁, i₁, o₁⟩ := K₁ (4 * Real.pi * k)
    ((le_max_left _ _).trans (hn.trans hkn))
  obtain ⟨Φ₄, s₄, d₄, l₄, m₄, i₄, o₄⟩ := K₄ (4 * Real.pi * k)
    (((le_max_left _ _).trans (le_max_right _ _)).trans (hn.trans hkn))
  obtain ⟨Φ₂, s₂, d₂, l₂, m₂, i₂, o₂⟩ := K₂ (4 * Real.pi * k)
    (((le_max_right _ _).trans (le_max_right _ _)).trans (hn.trans hkn))
  let Ψ : E3 → E3 := Φ₁ ∘ (Φ₄ ∘ Φ₂)
  let u : E3 → E3 := lin F0 ∘ Ψ
  have cΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ := s₁.comp (s₄.comp s₂)
  have cu : ContDiff ℝ (⊤ : ℕ∞) u := (lin F0).contDiff.comp cΨ
  have df : ∀ {f : E3 → E3}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ x, DifferentiableAt ℝ f x :=
    fun h x => h.differentiable (by simp) x
  have hdet : ∀ x, det (grad u x) = 1 := by
    intro x
    have e0 : grad (lin F0) (Ψ x) = F0 := grad_of_hasFDerivAt (lin F0).hasFDerivAt
    rw [grad_comp (df (lin F0).contDiff _) (df cΨ x), det_mul, e0, det_F0,
      grad_comp (df s₁ _) (df (s₄.comp s₂) x), det_mul, d₁,
      grad_comp (df s₄ _) (df s₂ x), det_mul, d₄, d₂]
    norm_num
  -- uniform gradient bound
  have hlip : ∀ x y, ‖u x - u y‖ ≤ M * ‖x - y‖ := by
    intro x y
    have e : u x - u y = lin F0 (Ψ x - Ψ y) := by simp only [u, Function.comp_apply, map_sub]
    have h3 : ‖Ψ x - Ψ y‖ ≤ C₁ * (C₄ * (C₂ * ‖x - y‖)) :=
      (l₁ _ _).trans (mul_le_mul_of_nonneg_left
        ((l₄ _ _).trans (mul_le_mul_of_nonneg_left (l₂ x y) hC₄)) hC₁)
    rw [e]
    refine ((lin F0).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_eq ?_)
    simp only [M]; ring
  have hentry : ∀ x i j, |grad u x i j| ≤ M := by
    intro x i j
    have h1 : ‖fderiv ℝ u x‖ ≤ M :=
      norm_fderiv_le_of_lip' ℝ hM (Eventually.of_forall fun y => hlip y x)
    have h2 := (fderiv ℝ u x).le_opNorm (Pi.single j 1)
    have h3 : ‖(Pi.single j 1 : E3)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
      rcases eq_or_ne l j with rfl | h
      · rw [Pi.single_eq_same, norm_one]
      · rw [Pi.single_eq_of_ne h, norm_zero]; exact zero_le_one
    replace h2 := h2.trans (mul_le_of_le_one_right (norm_nonneg _) h3)
    exact (norm_le_pi_norm (fderiv ℝ u x (Pi.single j 1)) i).trans (h2.trans h1)
  -- in the interior, the gradient is that of the rescaled periodic map
  have hin : ∀ x ∈ ball m (1 / 2 - 2 * δ), grad u x = F0 + grad (φ ε) ((k : ℝ) • x) := by
    intro x hx
    have x1 : x ∈ ball m (1 / 2 - δ) := ball_subset_ball (by linarith) hx
    have hx' : ‖x - m‖ < 1 / 2 - 2 * δ := by rwa [mem_ball, dist_eq_norm] at hx
    have a2 := m₂ x
    have a4 := m₄ (Φ₂ x)
    have x2 : Φ₂ x ∈ ball m (1 / 2 - δ) := by
      rw [mem_ball, dist_eq_norm]
      have := norm_add_le (Φ₂ x - x) (x - m)
      rw [sub_add_sub_cancel] at this
      linarith
    have x4 : Φ₄ (Φ₂ x) ∈ ball m (1 / 2 - δ) := by
      rw [mem_ball, dist_eq_norm]
      have h1 := norm_add_le (Φ₂ x - x) (x - m)
      have h2 := norm_add_le (Φ₄ (Φ₂ x) - Φ₂ x) (Φ₂ x - m)
      rw [sub_add_sub_cancel] at h1 h2
      linarith
    have e2 := i₂ x (hone x x1)
    have e4 := (s₂.continuous.tendsto x).eventually (i₄ _ (hone _ x2))
    have e1 := ((s₄.continuous.comp s₂.continuous).tendsto x).eventually (i₁ _ (hone _ x4))
    have hΨ : Ψ =ᶠ[𝓝 x] fun y => (k : ℝ)⁻¹ • S ε ((k : ℝ) • y) := by
      filter_upwards [e2, e4, e1] with y y2 y4 y1
      have z2 : Φ₂ y = (k : ℝ)⁻¹ • shear c2 b2 ε ((k : ℝ) • y) :=
        y2.trans (rescaled_shear c2 b2 ε hk y)
      have z4 : Φ₄ (Φ₂ y) = (k : ℝ)⁻¹ • shear c4 b4 (ε ^ 2) ((k : ℝ) • Φ₂ y) :=
        y4.trans (rescaled_shear c4 b4 (ε ^ 2) hk _)
      have z1 : Φ₁ (Φ₄ (Φ₂ y)) = (k : ℝ)⁻¹ • shear c1 b1 ε ((k : ℝ) • Φ₄ (Φ₂ y)) :=
        y1.trans (rescaled_shear c1 b1 ε hk _)
      change Φ₁ (Φ₄ (Φ₂ y)) = _
      rw [z1, z4, z2, smul_inv_smul₀ hk', smul_inv_smul₀ hk', S]
    have hS := (hasFDerivAt_S ε ((k : ℝ) • x)).comp x ((hasFDerivAt_id x).const_smul (k : ℝ))
    have hS' := (lin F0).hasFDerivAt.comp x (hS.const_smul (k : ℝ)⁻¹)
    have hu : u =ᶠ[𝓝 x] fun y => lin F0 ((k : ℝ)⁻¹ • S ε ((k : ℝ) • y)) :=
      hΨ.mono fun y hy => congrArg (lin F0) hy
    rw [grad_φ, gradU]
    refine grad_of_hasFDerivAt ((HasFDerivAt.congr_of_eventuallyEq ?_ hu))
    refine HasFDerivAt.congr_fderiv hS' ?_
    rw [← lin_comp]
    ext y i
    simp [mulVec_smul, smul_smul, inv_mul_cancel₀ hk']
  -- pointwise energy bound
  have hper0 : ∀ y, 0 ≤ c + T y := fun y => by
    refine le_trans (N_nonneg r ?_) (hbound y)
    rw [grad_φ]; exact det_gradU _ _ _
  let D : Set E3 := (ball m (1 / 2 - 2 * δ))ᶜ
  have hDm : MeasurableSet D := measurableSet_ball.compl
  have hpt : ∀ x, N r (grad u x) ≤ (c + T ((k : ℝ) • x)) + D.indicator (fun _ => B) x := by
    intro x
    by_cases hx : x ∈ ball m (1 / 2 - 2 * δ)
    · rw [indicator_of_notMem (show x ∉ D from fun h => h hx), add_zero, hin x hx]
      exact hbound _
    · rw [indicator_of_mem (show x ∈ D from hx)]
      linarith [hNB _ (hentry x), hper0 ((k : ℝ) • x)]
  -- integration
  have hcont : Continuous fun x => N r (grad u x) := by
    have hg : Continuous (grad u) := by
      have h1 : Continuous (fderiv ℝ u) := cu.continuous_fderiv (by simp)
      exact continuous_matrix fun i j =>
        (continuous_apply i).comp (h1.clm_apply continuous_const)
    exact (continuous_N hr hr').comp hg
  have cTk : Continuous fun x : E3 => T ((k : ℝ) • x) := cT.comp (continuous_const_smul _)
  have iT : IntegrableOn (fun x : E3 => T ((k : ℝ) • x)) cube := cTk.integrableOn_Icc
  have ic : ∀ a : ℝ, IntegrableOn (fun _ : E3 => a) cube := fun a =>
    continuous_const.integrableOn_Icc
  have icT : IntegrableOn (fun x : E3 => c + T ((k : ℝ) • x)) cube := (ic c).add iT
  have iD : IntegrableOn (D.indicator fun _ : E3 => B) cube := (ic B).indicator hDm
  have hsub : ball m (1 / 2 - 2 * δ) ⊆ cube := by
    intro x hx
    rw [mem_ball, dist_pi_lt_iff (by linarith)] at hx
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · have := abs_lt.1 (hx i)
      simp only [m] at this
      simp only [Pi.zero_apply, Pi.one_apply]
      linarith [this.1, this.2]
  have hvol : volume.real (cube ∩ D) ≤ 12 * δ := by
    have e : cube ∩ D = cube \ ball m (1 / 2 - 2 * δ) := rfl
    have v1 : volume.real cube = 1 := by rw [measureReal_def, volume_cube]; simp
    have v2 : volume.real (ball m (1 / 2 - 2 * δ)) = (1 - 4 * δ) ^ 3 := by
      rw [measureReal_def, Real.volume_pi_ball _ (by linarith),
        ENNReal.toReal_ofReal (by have : 0 ≤ 1 / 2 - 2 * δ := by linarith
                                  positivity)]
      simp only [Fintype.card_fin]; ring
    rw [e, measureReal_diff hsub measurableSet_ball (by rw [volume_cube]; simp), v1, v2]
    nlinarith [sq_nonneg δ, mul_nonneg hδ.le (sq_nonneg δ)]
  have hle : ∫ x in cube, N r (grad u x) ≤ c + B * (12 * δ) := by
    calc ∫ x in cube, N r (grad u x)
        ≤ ∫ x in cube, ((c + T ((k : ℝ) • x)) + D.indicator (fun _ => B) x) :=
          setIntegral_mono hcont.integrableOn_Icc (icT.add iD) hpt
      _ = c + volume.real (cube ∩ D) * B := by
          rw [integral_add icT iD, integral_add (ic c) iT, hmean k hk, setIntegral_indicator hDm,
            setIntegral_const, setIntegral_const, measureReal_def, volume_cube]
          simp
      _ ≤ _ := by nlinarith
  refine ⟨u, cu, ⟨tsupport θ, θ.hasCompactSupport, ?_, ?_⟩, hdet, hcont.integrableOn_Icc, ?_⟩
  · intro x hx i
    rw [hts, mem_closedBall, dist_pi_le_iff (by linarith)] at hx
    have := abs_le.1 (hx i)
    simp only [m] at this
    constructor <;> linarith [this.1, this.2]
  · intro x hx
    change F0 *ᵥ Φ₁ (Φ₄ (Φ₂ x)) = _
    rw [o₂ x hx, o₄ x hx, o₁ x hx]
  · rw [N_F0 hr]; linarith

end Morrey
