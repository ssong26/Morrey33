import Mathlib
import Compressible.Basic

/-! # Rotations, the support functions `K a`, and signed singular values

`K a F = sup tr (Q₁ diag(a) Q₂ F)` over rotations `Q₁, Q₂`. It is convex and continuous in `F`.
When `|a₀| ≤ a₁ ≤ a₂` it equals `a · lam F`, where `lam F` are the signed singular values. -/

open Matrix Filter Topology

namespace Morrey

local notation "E3" => Fin 3 → ℝ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- Rotations. -/
def SO : Set M3 := {Q | Qᵀ * Q = 1 ∧ det Q = 1}

lemma SO_one : (1 : M3) ∈ SO := by simp [SO]

lemma SO_mul {A B : M3} (hA : A ∈ SO) (hB : B ∈ SO) : A * B ∈ SO := by
  refine ⟨?_, by rw [det_mul, hA.2, hB.2, one_mul]⟩
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA.1, Matrix.one_mul, hB.1]

lemma SO_transpose {A : M3} (hA : A ∈ SO) : Aᵀ ∈ SO :=
  ⟨by rw [transpose_transpose]; exact mul_eq_one_comm.1 hA.1, by rw [det_transpose, hA.2]⟩

lemma SO_col {Q : M3} (hQ : Q ∈ SO) (j : Fin 3) : Q 0 j ^ 2 + Q 1 j ^ 2 + Q 2 j ^ 2 = 1 := by
  have := congrFun (congrFun hQ.1 j) j
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, one_apply_eq] at this
  linarith

lemma SO_row {Q : M3} (hQ : Q ∈ SO) (i : Fin 3) : Q i 0 ^ 2 + Q i 1 ^ 2 + Q i 2 ^ 2 = 1 :=
  SO_col (SO_transpose hQ) i

lemma SO_abs_le {Q : M3} (hQ : Q ∈ SO) (i j : Fin 3) : |Q i j| ≤ 1 := by
  have h := SO_row hQ i
  rw [← sq_le_one_iff_abs_le_one]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (Q i 0), sq_nonneg (Q i 1), sq_nonneg (Q i 2)]

lemma SO_adjugate {Q : M3} (hQ : Q ∈ SO) : adjugate Q = Qᵀ := by
  have h := mul_adjugate Q
  rw [hQ.2, one_smul] at h
  calc adjugate Q = Qᵀ * Q * adjugate Q := by rw [hQ.1, Matrix.one_mul]
    _ = Qᵀ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- The trace of a rotation is at least `-1`. -/
lemma SO_trace {Q : M3} (hQ : Q ∈ SO) : -1 ≤ Q 0 0 + Q 1 1 + Q 2 2 := by
  have h := SO_adjugate hQ
  rw [adjugate_fin_three] at h
  have a0 := congrFun (congrFun h 0) 0
  have a1 := congrFun (congrFun h 1) 1
  have a2 := congrFun (congrFun h 2) 2
  simp at a0 a1 a2
  have r0 := SO_row hQ 0; have r1 := SO_row hQ 1; have r2 := SO_row hQ 2
  have c0 := SO_col hQ 0; have c1 := SO_col hQ 1; have c2 := SO_col hQ 2
  by_contra hlt
  push Not at hlt
  have x0 : (1 + (Q 0 0 + Q 1 1 + Q 2 2)) * (1 + Q 0 0 - Q 1 1 - Q 2 2) = (Q 2 1 - Q 1 2) ^ 2 := by
    linear_combination (-2) * a0 - r1 - r2 + c0
  have x1 : (1 + (Q 0 0 + Q 1 1 + Q 2 2)) * (1 + Q 1 1 - Q 0 0 - Q 2 2) = (Q 0 2 - Q 2 0) ^ 2 := by
    linear_combination (-2) * a1 - r0 - r2 + c1
  have x2 : (1 + (Q 0 0 + Q 1 1 + Q 2 2)) * (1 + Q 2 2 - Q 0 0 - Q 1 1) = (Q 1 0 - Q 0 1) ^ 2 := by
    linear_combination (-2) * a2 - r0 - r1 + c2
  nlinarith [sq_nonneg (Q 2 1 - Q 1 2), sq_nonneg (Q 0 2 - Q 2 0), sq_nonneg (Q 1 0 - Q 0 1)]

/-- `|a₀| ≤ a₁ ≤ a₂`. -/
def Ord (a : E3) : Prop := -a 1 ≤ a 0 ∧ a 0 ≤ a 1 ∧ a 1 ≤ a 2

lemma signR : diagonal ![1, -1, -1] ∈ SO := by
  constructor
  · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; fin_cases i <;> simp
  · simp [det_diagonal, Fin.prod_univ_three]

lemma trace_expand (A B : M3) (a l : E3) : trace (A * diagonal a * B * diagonal l) =
    A 0 0 * B 0 0 * (a 0 * l 0) + A 0 1 * B 1 0 * (a 1 * l 0) + A 0 2 * B 2 0 * (a 2 * l 0)
    + A 1 0 * B 0 1 * (a 0 * l 1) + A 1 1 * B 1 1 * (a 1 * l 1) + A 1 2 * B 2 1 * (a 2 * l 1)
    + A 2 0 * B 0 2 * (a 0 * l 2) + A 2 1 * B 1 2 * (a 1 * l 2) + A 2 2 * B 2 2 * (a 2 * l 2) := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Trace inequality for rotations and ordered diagonal matrices. -/
theorem trace_le {A B : M3} (hA : A ∈ SO) (hB : B ∈ SO) {a l : E3} (ha : Ord a) (hl : Ord l) :
    trace (A * diagonal a * B * diagonal l) ≤ a 0 * l 0 + a 1 * l 1 + a 2 * l 2 := by
  have c0 := SO_col hA 0; have c1 := SO_col hA 1; have c2 := SO_col hA 2
  have r2 := SO_row hA 2
  have d0 := SO_row hB 0; have d1 := SO_row hB 1; have d2 := SO_row hB 2
  have s2 := SO_col hB 2
  have tpm := SO_trace (SO_mul (SO_mul hA hB) signR)
  have tmp := SO_trace (SO_mul (SO_mul hB hA) signR)
  simp [Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply] at tpm tmp
  have tmp' : -1 ≤ A 0 0 * B 0 0 + A 1 0 * B 0 1 + A 2 0 * B 0 2 - A 0 1 * B 1 0 - A 1 1 * B 1 1
      - A 2 1 * B 1 2 - A 0 2 * B 2 0 - A 1 2 * B 2 1 - A 2 2 * B 2 2 := by linarith
  clear tmp
  rw [trace_expand]
  have sq := fun x y : ℝ => sq_nonneg (x - y)
  have sp := fun x y : ℝ => sq_nonneg (x + y)
  have f33 : A 2 2 * B 2 2 ≤ 1 := by
    nlinarith [sq (A 2 2) (B 2 2), sq_nonneg (A 0 2), sq_nonneg (A 1 2), sq_nonneg (B 2 0),
      sq_nonneg (B 2 1)]
  have f3p : A 0 2 * B 2 0 + A 1 2 * B 2 1 + A 2 2 * B 2 2 ≤ 1 := by
    linarith [sq (A 0 2) (B 2 0), sq (A 1 2) (B 2 1), sq (A 2 2) (B 2 2)]
  have f3m : -(A 0 2 * B 2 0) + A 1 2 * B 2 1 + A 2 2 * B 2 2 ≤ 1 := by
    linarith [sp (A 0 2) (B 2 0), sq (A 1 2) (B 2 1), sq (A 2 2) (B 2 2)]
  have fp3 : A 2 0 * B 0 2 + A 2 1 * B 1 2 + A 2 2 * B 2 2 ≤ 1 := by
    linarith [sq (A 2 0) (B 0 2), sq (A 2 1) (B 1 2), sq (A 2 2) (B 2 2)]
  have fm3 : -(A 2 0 * B 0 2) + A 2 1 * B 1 2 + A 2 2 * B 2 2 ≤ 1 := by
    linarith [sp (A 2 0) (B 0 2), sq (A 2 1) (B 1 2), sq (A 2 2) (B 2 2)]
  have fpp : A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 0 2 * B 2 0 + A 1 0 * B 0 1 + A 1 1 * B 1 1
      + A 1 2 * B 2 1 + A 2 0 * B 0 2 + A 2 1 * B 1 2 + A 2 2 * B 2 2 ≤ 3 := by
    linarith [sq (A 0 0) (B 0 0), sq (A 0 1) (B 1 0), sq (A 0 2) (B 2 0), sq (A 1 0) (B 0 1),
      sq (A 1 1) (B 1 1), sq (A 1 2) (B 2 1), sq (A 2 0) (B 0 2), sq (A 2 1) (B 1 2),
      sq (A 2 2) (B 2 2)]
  have fmm : A 0 0 * B 0 0 - A 0 1 * B 1 0 - A 0 2 * B 2 0 - A 1 0 * B 0 1 + A 1 1 * B 1 1
      + A 1 2 * B 2 1 - A 2 0 * B 0 2 + A 2 1 * B 1 2 + A 2 2 * B 2 2 ≤ 3 := by
    linarith [sq (A 0 0) (B 0 0), sp (A 0 1) (B 1 0), sp (A 0 2) (B 2 0), sp (A 1 0) (B 0 1),
      sq (A 1 1) (B 1 1), sq (A 1 2) (B 2 1), sp (A 2 0) (B 0 2), sq (A 2 1) (B 1 2),
      sq (A 2 2) (B 2 2)]
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨l1, l2, l3⟩ := hl
  generalize A 0 0 * B 0 0 = c00 at *
  generalize A 0 1 * B 1 0 = c01 at *
  generalize A 0 2 * B 2 0 = c02 at *
  generalize A 1 0 * B 0 1 = c10 at *
  generalize A 1 1 * B 1 1 = c11 at *
  generalize A 1 2 * B 2 1 = c12 at *
  generalize A 2 0 * B 0 2 = c20 at *
  generalize A 2 1 * B 1 2 = c21 at *
  generalize A 2 2 * B 2 2 = c22 at *
  have fpm : -(c00 + c01 + c02) + (c10 + c11 + c12) + (c20 + c21 + c22) ≤ 1 := by linarith
  have fmp : -(c00 + c10 + c20) + (c01 + c11 + c21) + (c02 + c12 + c22) ≤ 1 := by linarith
  have g1 : 0 ≤ a 2 - a 1 := by linarith
  have g2 : 0 ≤ a 1 + a 0 := by linarith
  have g3 : 0 ≤ a 1 - a 0 := by linarith
  have h1 : 0 ≤ l 2 - l 1 := by linarith
  have h2 : 0 ≤ l 1 + l 0 := by linarith
  have h3 : 0 ≤ l 1 - l 0 := by linarith
  have m := fun {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : u ≤ v) =>
    mul_nonneg (mul_nonneg hx hy) (sub_nonneg.2 h)
  linarith [m g1 h1 f33, m g1 h2 f3p, m g1 h3 f3m, m g2 h1 fp3, m g3 h1 fm3, m g2 h2 fpp,
    m g3 h3 fmm, m g2 h3 fpm, m g3 h2 fmp]

/-- Sum of the absolute values of the entries. -/
def n1 (F : M3) : ℝ := ∑ i, ∑ j, |F i j|

lemma n1_nonneg (F : M3) : 0 ≤ n1 F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

def s1 (a : E3) : ℝ := ∑ k, |a k|

lemma s1_nonneg (a : E3) : 0 ≤ s1 a := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma trace_bound {A B : M3} (hA : A ∈ SO) (hB : B ∈ SO) (a : E3) (F : M3) :
    trace (A * diagonal a * B * F) ≤ s1 a * n1 F := by
  have hC : ∀ i j, |(A * diagonal a * B) i j| ≤ s1 a := by
    intro i j
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [mul_diagonal, abs_mul, abs_mul]
    have h1 := SO_abs_le hA i k
    have h2 := SO_abs_le hB k j
    calc |A i k| * |a k| * |B k j| ≤ 1 * |a k| * 1 := by gcongr
      _ = |a k| := by ring
  generalize A * diagonal a * B = C at hC
  rw [trace_mul_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, n1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc F i j * C j i ≤ |F i j * C j i| := le_abs_self _
    _ = |C j i| * |F i j| := by rw [abs_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC j i) (abs_nonneg _)

/-- Support function of the set `{Q₁ diag(a) Q₂}`. -/
noncomputable def K (a : E3) (F : M3) : ℝ :=
  ⨆ p : SO × SO, trace ((p.1 : M3) * diagonal a * (p.2 : M3) * F)

instance : Nonempty SO := ⟨⟨1, SO_one⟩⟩

lemma bdd_K (a : E3) (F : M3) : BddAbove (Set.range fun p : SO × SO =>
    trace ((p.1 : M3) * diagonal a * (p.2 : M3) * F)) :=
  ⟨s1 a * n1 F, by rintro _ ⟨p, rfl⟩; exact trace_bound p.1.2 p.2.2 a F⟩

lemma le_K {A B : M3} (hA : A ∈ SO) (hB : B ∈ SO) (a : E3) (F : M3) :
    trace (A * diagonal a * B * F) ≤ K a F :=
  le_ciSup (bdd_K a F) (⟨A, hA⟩, ⟨B, hB⟩)

lemma K_convex (a : E3) (F G : M3) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    K a (p • F + q • G) ≤ p * K a F + q * K a G := by
  refine ciSup_le fun x => ?_
  rw [Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_K x.1.2 x.2.2 a F) hp)
    (mul_le_mul_of_nonneg_left (le_K x.1.2 x.2.2 a G) hq)

lemma K_lip (a : E3) (F G : M3) : K a F - K a G ≤ s1 a * n1 (F - G) := by
  rw [sub_le_iff_le_add]
  refine ciSup_le fun x => ?_
  have h1 := trace_bound x.1.2 x.2.2 a (F - G)
  have h2 := le_K x.1.2 x.2.2 a G
  rw [Matrix.mul_sub, trace_sub] at h1
  linarith

lemma continuous_entry (i j : Fin 3) : Continuous fun F : M3 => F i j :=
  (continuous_apply j).comp (continuous_apply i)

lemma continuous_n1 : Continuous n1 := by
  unfold n1
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_entry i j).abs

lemma n1_neg (F : M3) : n1 (-F) = n1 F := by simp [n1]

lemma K_abs (a : E3) (F G : M3) : |K a F - K a G| ≤ s1 a * n1 (F - G) := by
  refine abs_le.2 ⟨?_, K_lip a F G⟩
  have := K_lip a G F
  rw [← neg_sub F G, n1_neg] at this
  linarith

lemma continuous_K (a : E3) : Continuous (K a) := by
  rw [continuous_iff_continuousAt]
  intro G
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun F => s1 a * n1 (F - G)) (𝓝 G) (𝓝 0) := by
    have : Continuous fun F => s1 a * n1 (F - G) :=
      continuous_const.mul (continuous_n1.comp (continuous_id.sub continuous_const))
    simpa [n1] using this.tendsto G
  exact squeeze_zero (fun _ => dist_nonneg) (fun F => K_abs a F G) h

lemma K_iso_le {Q R : M3} (hQ : Q ∈ SO) (hR : R ∈ SO) (a : E3) (F : M3) :
    K a (Q * F * R) ≤ K a F := by
  refine ciSup_le fun x => ?_
  have := le_K (SO_mul hR x.1.2) (SO_mul x.2.2 hQ) a F
  refine le_trans (le_of_eq ?_) this
  calc trace ((x.1 : M3) * diagonal a * (x.2 : M3) * (Q * F * R))
      = trace (((x.1 : M3) * diagonal a * (x.2 : M3) * Q * F) * R) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

lemma K_iso {Q R : M3} (hQ : Q ∈ SO) (hR : R ∈ SO) (a : E3) (F : M3) :
    K a (Q * F * R) = K a F := by
  refine le_antisymm (K_iso_le hQ hR a F) ?_
  have h := K_iso_le (SO_transpose hQ) (SO_transpose hR) a (Q * F * R)
  have e : Qᵀ * (Q * F * R) * Rᵀ = F := by
    calc _ = (Qᵀ * Q) * F * (R * Rᵀ) := by simp only [Matrix.mul_assoc]
      _ = F := by rw [hQ.1, mul_eq_one_comm.1 hR.1, Matrix.one_mul, Matrix.mul_one]
  rwa [e] at h

lemma K_diagonal {a l : E3} (ha : Ord a) (hl : Ord l) :
    K a (diagonal l) = a 0 * l 0 + a 1 * l 1 + a 2 * l 2 := by
  refine le_antisymm (ciSup_le fun x => trace_le x.1.2 x.2.2 ha hl) ?_
  refine le_trans (le_of_eq ?_) (le_K SO_one SO_one a (diagonal l))
  rw [trace_expand]; simp

/-- Signed singular values. -/
noncomputable def lam (F : M3) : E3 :=
  ![K ![1, 1, 1] F - K ![0, 1, 1] F, K ![0, 1, 1] F - K ![0, 0, 1] F, K ![0, 0, 1] F]

lemma ord111 : Ord ![1, 1, 1] := by norm_num [Ord]
lemma ord011 : Ord ![0, 1, 1] := by norm_num [Ord]
lemma ord001 : Ord ![0, 0, 1] := by norm_num [Ord]

lemma lam_iso {Q R : M3} (hQ : Q ∈ SO) (hR : R ∈ SO) (F : M3) : lam (Q * F * R) = lam F := by
  simp only [lam, K_iso hQ hR]

lemma lam_diagonal {l : E3} (hl : Ord l) : lam (diagonal l) = l := by
  funext i
  simp only [lam, K_diagonal ord111 hl, K_diagonal ord011 hl, K_diagonal ord001 hl]
  fin_cases i <;> simp

lemma continuous_lam (i : Fin 3) : Continuous fun F => lam F i := by
  have := continuous_K
  fin_cases i <;> simp [lam] <;> fun_prop

lemma lam_lip (i : Fin 3) (F G : M3) : |lam F i - lam G i| ≤ 5 * n1 (F - G) := by
  have h1 := K_abs ![1, 1, 1] F G
  have h2 := K_abs ![0, 1, 1] F G
  have h3 := K_abs ![0, 0, 1] F G
  have hn := n1_nonneg (F - G)
  simp [s1, Fin.sum_univ_three] at h1 h2 h3
  rw [abs_le] at *
  fin_cases i <;> simp [lam] <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Signed singular value decomposition of an invertible matrix. -/
theorem exists_svd (F : M3) (hF : det F ≠ 0) :
    ∃ Q R : M3, ∃ l : E3, Q ∈ SO ∧ R ∈ SO ∧ Ord l ∧ F = Q * diagonal l * R := by
  obtain ⟨V, μ, hV, hmono, hD⟩ := exists_sorted_spectral F
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  have hdV : det V * det V = 1 := by
    have := congrArg det hV
    simpa [det_mul] using this
  have hprod : μ 0 * μ 1 * μ 2 = det F ^ 2 := by
    have := congrArg det hD
    simp only [det_mul, det_transpose, det_diagonal, Fin.prod_univ_three] at this
    linear_combination -this + det F ^ 2 * hdV
  have hnn : ∀ i, 0 ≤ μ i := by
    intro i
    have h := congrFun (congrFun hD i) i
    rw [diagonal_apply_eq, show Vᵀ * (Fᵀ * F) * V = (F * V)ᵀ * (F * V) by
      simp only [transpose_mul, Matrix.mul_assoc]] at h
    rw [← h, Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => by simpa using mul_self_nonneg ((F * V) j i)
  have hdF : 0 < det F ^ 2 := by positivity
  have hpos : ∀ i, 0 < μ i := by
    intro i
    refine lt_of_le_of_ne (hnn i) fun h => ?_
    fin_cases i <;> simp at h <;> rw [← h] at hprod <;> simp at hprod <;> exact hF (pow_eq_zero_iff two_ne_zero |>.1 hprod.symm)
  let l : E3 := fun i => √(μ i)
  let k : E3 := fun i => (l i)⁻¹
  have hl : ∀ i, 0 < l i := fun i => Real.sqrt_pos.2 (hpos i)
  have hll : ∀ i, l i * l i = μ i := fun i => Real.mul_self_sqrt (hnn i)
  have hlk : ∀ i, l i * k i = 1 := fun i => mul_inv_cancel₀ (hl i).ne'
  have hkl : diagonal k * diagonal l = (1 : M3) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [mul_comm]; exact hlk i
  have hlk' : diagonal l * diagonal k = (1 : M3) := mul_eq_one_comm.1 hkl
  have hμ : diagonal μ = diagonal l * diagonal l := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; exact (hll i).symm
  let Q := F * V * diagonal k
  have hQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = diagonal k * (Vᵀ * (Fᵀ * F) * V) * diagonal k := by
          simp only [Q, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = (diagonal k * diagonal l) * (diagonal l * diagonal k) := by
          rw [hD, hμ]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hkl, hlk', Matrix.mul_one]
  have hFe : F = Q * diagonal l * Vᵀ := by
    calc F = F * (V * Vᵀ) := by rw [hVV, Matrix.mul_one]
      _ = F * V * (diagonal k * diagonal l) * Vᵀ := by
          rw [hkl, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Q, Matrix.mul_assoc]
  have hdQ : det Q * det Q = 1 := by
    have := congrArg det hQ
    simpa [det_mul] using this
  -- sign corrections
  have J : ∀ {A : M3}, Aᵀ * A = 1 → det A * det A = 1 → A * diagonal ![det A, 1, 1] ∈ SO := by
    intro A h1 h2
    have e : diagonal ![det A, 1, 1] * diagonal ![det A, 1, 1] = (1 : M3) := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; fin_cases i <;> simp [h2]
    refine ⟨?_, ?_⟩
    · rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, h1,
        Matrix.one_mul, e]
    · rw [det_mul, det_diagonal, Fin.prod_univ_three]; simpa using h2
  refine ⟨Q * diagonal ![det Q, 1, 1], (V * diagonal ![det V, 1, 1])ᵀ,
    ![det Q * det V * l 0, l 1, l 2], J hQ hdQ, SO_transpose (J hV hdV), ?_, ?_⟩
  · have h01 : l 0 ≤ l 1 := Real.sqrt_le_sqrt (hmono (by decide))
    have h12 : l 1 ≤ l 2 := Real.sqrt_le_sqrt (hmono (by decide))
    have h0 := hl 0
    have hs : (det Q * det V) * (det Q * det V) = 1 := by
      calc _ = (det Q * det Q) * (det V * det V) := by ring
        _ = 1 := by rw [hdQ, hdV, one_mul]
    rcases mul_self_eq_one_iff.1 hs with e | e <;> simp [Ord, e] <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  · conv_lhs => rw [hFe]
    rw [transpose_mul, diagonal_transpose]
    have e : diagonal ![det Q, 1, 1] * diagonal ![det Q * det V * l 0, l 1, l 2]
        * diagonal ![det V, 1, 1] = diagonal l := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; funext i; fin_cases i
      · simp
        calc det Q * (det Q * det V * l 0) * det V
            = (det Q * det Q) * (det V * det V) * l 0 := by ring
          _ = l 0 := by rw [hdQ, hdV]; ring
      · simp
      · simp
    calc Q * diagonal l * Vᵀ = Q * (diagonal ![det Q, 1, 1]
          * diagonal ![det Q * det V * l 0, l 1, l 2] * diagonal ![det V, 1, 1]) * Vᵀ := by rw [e]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- A closed property of invertible matrices holds for all matrices. -/
theorem of_invertible {S : Set M3} (hS : IsClosed S) (h : ∀ F, det F ≠ 0 → F ∈ S) (F : M3) :
    F ∈ S := by
  let p : Polynomial ℝ := (-F).charpoly
  have hp : p ≠ 0 := (Matrix.charpoly_monic (-F)).ne_zero
  have hfin : {t : ℝ | p.eval t = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun t ht => ?_
    simpa [hp] using ht
  have hd : Dense {t : ℝ | p.eval t = 0}ᶜ := hfin.countable.dense_compl ℝ
  have hc : Continuous fun t : ℝ => F + t • (1 : M3) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsub : {t : ℝ | p.eval t = 0}ᶜ ⊆ (fun t : ℝ => F + t • (1 : M3)) ⁻¹' S := by
    intro t ht
    refine h _ fun h0 => ht ?_
    change p.eval t = 0
    rw [Matrix.eval_charpoly, ← h0]
    congr 1
    rw [sub_neg_eq_add, add_comm, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  have := (hS.preimage hc).closure_subset_iff.2 hsub
  rw [hd.closure_eq] at this
  simpa using this (Set.mem_univ 0)

/-- All the facts about signed singular values, for every matrix. -/
theorem lam_spec (F : M3) : Ord (lam F) ∧ det F = lam F 0 * lam F 1 * lam F 2 ∧
    (∀ y : ℝ, det (y • (1 : M3) - Fᵀ * F) =
      (y - lam F 0 ^ 2) * (y - lam F 1 ^ 2) * (y - lam F 2 ^ 2)) ∧
    ∀ a, Ord a → K a F = a 0 * lam F 0 + a 1 * lam F 1 + a 2 * lam F 2 := by
  have c := continuous_lam
  have cT : Continuous fun F : M3 => Fᵀ * F :=
    (continuous_id.matrix_transpose).matrix_mul continuous_id
  let S : Set M3 := {F | Ord (lam F)} ∩ ({F | det F = lam F 0 * lam F 1 * lam F 2} ∩
    ((⋂ y : ℝ, {F | det (y • (1 : M3) - Fᵀ * F) =
      (y - lam F 0 ^ 2) * (y - lam F 1 ^ 2) * (y - lam F 2 ^ 2)}) ∩
    ⋂ a : {a // Ord a}, {F | K a F = (a : E3) 0 * lam F 0 + (a : E3) 1 * lam F 1
      + (a : E3) 2 * lam F 2}))
  have hS : IsClosed S := by
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · exact (isClosed_le (c 1).neg (c 0)).inter
        ((isClosed_le (c 0) (c 1)).inter (isClosed_le (c 1) (c 2)))
    · exact isClosed_eq (continuous_id.matrix_det) (((c 0).mul (c 1)).mul (c 2))
    · refine isClosed_iInter fun y => isClosed_eq ((continuous_const.sub cT).matrix_det) ?_
      have := c 0; have := c 1; have := c 2
      fun_prop
    · refine isClosed_iInter fun a => isClosed_eq (continuous_K _) ?_
      have := c 0; have := c 1; have := c 2
      fun_prop
  have hF : F ∈ S := by
    refine of_invertible hS (fun F hF => ?_) F
    obtain ⟨Q, R, l, hQ, hR, hl, rfl⟩ := exists_svd F hF
    have hL : lam (Q * diagonal l * R) = l := by rw [lam_iso hQ hR, lam_diagonal hl]
    simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, hL]
    refine ⟨hl, ?_, fun y => ?_, fun a => ?_⟩
    · rw [det_mul, det_mul, hQ.2, hR.2, det_diagonal, Fin.prod_univ_three]; ring
    · have e : y • (1 : M3) - (Q * diagonal l * R)ᵀ * (Q * diagonal l * R)
          = Rᵀ * diagonal (fun i => y - l i ^ 2) * R := by
        have e1 : (Q * diagonal l * R)ᵀ * (Q * diagonal l * R)
            = Rᵀ * diagonal (fun i => l i ^ 2) * R := by
          calc _ = Rᵀ * diagonal l * (Qᵀ * Q) * diagonal l * R := by
                simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
            _ = Rᵀ * (diagonal l * diagonal l) * R := by
                rw [hQ.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [diagonal_mul_diagonal]; simp only [sq]
        have e2 : y • (1 : M3) = Rᵀ * diagonal (fun _ => y) * R := by
          have : (diagonal fun _ : Fin 3 => y) = y • (1 : M3) := (smul_one_eq_diagonal y).symm
          rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hR.1]
        rw [e1, e2, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
      rw [e, det_mul, det_mul, det_transpose, hR.2, det_diagonal, Fin.prod_univ_three]; ring
    · rw [K_iso hQ hR, K_diagonal a.2 hl]
  simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hF
  exact ⟨hF.1, hF.2.1, hF.2.2.1, fun a ha => hF.2.2.2 ⟨a, ha⟩⟩

end Morrey
