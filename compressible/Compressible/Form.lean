import Mathlib
import Compressible.HPoly
import Compressible.LamJet

/-! # Nonnegativity of the second coefficient of `h(lam F - (1,2,3))` along rank-one lines -/

open Filter Topology

namespace Morrey

section
variable {X : Type*} [TopologicalSpace X] {f g k : X → ℝ}
@[fun_prop] lemma continuous_h (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h (f w) (g w) (k w) := by unfold h; fun_prop
@[fun_prop] lemma continuous_h1 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h1 (f w) (g w) (k w) := by unfold h1; fun_prop
@[fun_prop] lemma continuous_h2 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h2 (f w) (g w) (k w) := by unfold h2; fun_prop
@[fun_prop] lemma continuous_h3 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h3 (f w) (g w) (k w) := by unfold h3; fun_prop
@[fun_prop] lemma continuous_h11 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h11 (f w) (g w) (k w) := by unfold h11; fun_prop
@[fun_prop] lemma continuous_h12 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h12 (f w) (g w) (k w) := by unfold h12; fun_prop
@[fun_prop] lemma continuous_h13 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h13 (f w) (g w) (k w) := by unfold h13; fun_prop
@[fun_prop] lemma continuous_h22 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h22 (f w) (g w) (k w) := by unfold h22; fun_prop
@[fun_prop] lemma continuous_h23 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h23 (f w) (g w) (k w) := by unfold h23; fun_prop
@[fun_prop] lemma continuous_h33 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => h33 (f w) (g w) (k w) := by unfold h33; fun_prop
@[fun_prop] lemma continuous_q1211 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q1211 (f w) (g w) (k w) := by unfold q1211; fun_prop
@[fun_prop] lemma continuous_q1212 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q1212 (f w) (g w) (k w) := by unfold q1212; fun_prop
@[fun_prop] lemma continuous_q1213 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q1213 (f w) (g w) (k w) := by unfold q1213; fun_prop
@[fun_prop] lemma continuous_q1222 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q1222 (f w) (g w) (k w) := by unfold q1222; fun_prop
@[fun_prop] lemma continuous_q1223 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q1223 (f w) (g w) (k w) := by unfold q1223; fun_prop
@[fun_prop] lemma continuous_q1233 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q1233 (f w) (g w) (k w) := by unfold q1233; fun_prop
@[fun_prop] lemma continuous_q2311 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q2311 (f w) (g w) (k w) := by unfold q2311; fun_prop
@[fun_prop] lemma continuous_q2312 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q2312 (f w) (g w) (k w) := by unfold q2312; fun_prop
@[fun_prop] lemma continuous_q2313 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q2313 (f w) (g w) (k w) := by unfold q2313; fun_prop
@[fun_prop] lemma continuous_q2322 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q2322 (f w) (g w) (k w) := by unfold q2322; fun_prop
@[fun_prop] lemma continuous_q2323 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q2323 (f w) (g w) (k w) := by unfold q2323; fun_prop
@[fun_prop] lemma continuous_q2333 (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun w => q2333 (f w) (g w) (k w) := by unfold q2333; fun_prop
end

/-- A quadratic form in three variables with positive leading minors is nonnegative. -/
lemma quad3_nonneg {a b c d e f : ℝ} (x y z : ℝ) (h1 : 0 < a) (h2 : 0 < 4 * a * d - b ^ 2)
    (h3 : 0 < 4 * (4 * a * d - b ^ 2) * (4 * a * f - c ^ 2) - (4 * a * e - 2 * b * c) ^ 2) :
    0 ≤ x ^ 2 * a + x * y * b + x * z * c + y ^ 2 * d + y * z * e + z ^ 2 * f := by
  have k1 : 4 * a * (x ^ 2 * a + x * y * b + x * z * c + y ^ 2 * d + y * z * e + z ^ 2 * f)
      = (2 * a * x + b * y + c * z) ^ 2 + ((4 * a * d - b ^ 2) * y ^ 2
        + (4 * a * e - 2 * b * c) * (y * z) + (4 * a * f - c ^ 2) * z ^ 2) := by ring
  generalize 4 * a * d - b ^ 2 = A at *
  generalize 4 * a * e - 2 * b * c = B at *
  generalize 4 * a * f - c ^ 2 = D at *
  have k2 : 0 ≤ A * y ^ 2 + B * (y * z) + D * z ^ 2 := by
    have : 0 ≤ 4 * A * (A * y ^ 2 + B * (y * z) + D * z ^ 2) := by
      nlinarith [sq_nonneg (2 * A * y + B * z), mul_nonneg h3.le (sq_nonneg z)]
    exact nonneg_of_mul_nonneg_right this (by linarith)
  refine nonneg_of_mul_nonneg_right (a := 4 * a) ?_ (by linarith)
  rw [k1]; positivity

/-- The inequalities on the partial derivatives of `h` that are needed near `0`. -/
structure Good (x y z : ℝ) : Prop where
  hx : |x| < 1 / 4
  hy : |y| < 1 / 4
  hz : |z| < 1 / 4
  p1 : 0 < h11 x y z
  p2 : 0 < h22 x y z
  p3 : 0 < h33 x y z
  a12 : 0 < (2 + y) * h2 x y z - (1 + x) * h1 x y z
  a13 : 0 < (3 + z) * h3 x y z - (1 + x) * h1 x y z
  a23 : 0 < (3 + z) * h3 x y z - (2 + y) * h2 x y z
  b12 : 0 < ((2 + y) - (1 + x)) * (h12 x y z - √(h11 x y z) * √(h22 x y z)) + (h2 x y z - h1 x y z)
  b13 : 0 < ((3 + z) - (1 + x)) * (h13 x y z - √(h11 x y z) * √(h33 x y z)) + (h3 x y z - h1 x y z)
  b23 : 0 < ((3 + z) - (2 + y)) * (h23 x y z - √(h22 x y z) * √(h33 x y z)) + (h3 x y z - h2 x y z)
  c13 : 0 < ((1 + x) + (3 + z)) * (√(h11 x y z) * √(h33 x y z) - h13 x y z) + (h1 x y z + h3 x y z)
  c12 : 0 ≤ (3 + x + y) ^ 2 * (h11 x y z * h22 x y z)
    - ((3 + x + y) * h12 x y z - (h1 x y z + h2 x y z)) ^ 2
  c23 : 0 ≤ (5 + y + z) ^ 2 * (h22 x y z * h33 x y z)
    - ((5 + y + z) * h23 x y z - (h2 x y z + h3 x y z)) ^ 2

theorem eventually_good : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, Good w.1 w.2.1 w.2.2 := by
  have pos : ∀ {f : ℝ × ℝ × ℝ → ℝ}, Continuous f → 0 < f 0 → ∀ᶠ w in 𝓝 0, 0 < f w :=
    fun hf h => hf.continuousAt.eventually (lt_mem_nhds h)
  have abs : ∀ {f : ℝ × ℝ × ℝ → ℝ}, Continuous f → f 0 = 0 → ∀ᶠ w in 𝓝 0, |f w| < 1 / 4 :=
    fun hf h => hf.abs.continuousAt.eventually (gt_mem_nhds (by simp only [h]; norm_num))
  have e1 := abs (f := fun w => w.1) (by fun_prop) rfl
  have e2 := abs (f := fun w => w.2.1) (by fun_prop) rfl
  have e3 := abs (f := fun w => w.2.2) (by fun_prop) rfl
  have p1 := pos (f := fun w => h11 w.1 w.2.1 w.2.2) (by fun_prop) (by norm_num [h11])
  have p2 := pos (f := fun w => h22 w.1 w.2.1 w.2.2) (by fun_prop) (by norm_num [h22])
  have p3 := pos (f := fun w => h33 w.1 w.2.1 w.2.2) (by fun_prop) (by norm_num [h33])
  have a12 := pos (f := fun w => (2 + w.2.1) * h2 w.1 w.2.1 w.2.2 - (1 + w.1) * h1 w.1 w.2.1 w.2.2)
    (by fun_prop) (by norm_num [h1, h2])
  have a13 := pos (f := fun w => (3 + w.2.2) * h3 w.1 w.2.1 w.2.2 - (1 + w.1) * h1 w.1 w.2.1 w.2.2)
    (by fun_prop) (by norm_num [h1, h3])
  have a23 := pos (f := fun w => (3 + w.2.2) * h3 w.1 w.2.1 w.2.2
    - (2 + w.2.1) * h2 w.1 w.2.1 w.2.2) (by fun_prop) (by norm_num [h2, h3])
  have b12 := pos (f := fun w => ((2 + w.2.1) - (1 + w.1)) * (h12 w.1 w.2.1 w.2.2
    - √(h11 w.1 w.2.1 w.2.2) * √(h22 w.1 w.2.1 w.2.2)) + (h2 w.1 w.2.1 w.2.2 - h1 w.1 w.2.1 w.2.2))
    (by fun_prop) (by norm_num [h1, h2, h11, h12, h22])
  have b13 := pos (f := fun w => ((3 + w.2.2) - (1 + w.1)) * (h13 w.1 w.2.1 w.2.2
    - √(h11 w.1 w.2.1 w.2.2) * √(h33 w.1 w.2.1 w.2.2)) + (h3 w.1 w.2.1 w.2.2 - h1 w.1 w.2.1 w.2.2))
    (by fun_prop) (by norm_num [h1, h3, h11, h13, h33])
  have b23 := pos (f := fun w => ((3 + w.2.2) - (2 + w.2.1)) * (h23 w.1 w.2.1 w.2.2
    - √(h22 w.1 w.2.1 w.2.2) * √(h33 w.1 w.2.1 w.2.2)) + (h3 w.1 w.2.1 w.2.2 - h2 w.1 w.2.1 w.2.2))
    (by fun_prop) (by norm_num [h2, h3, h22, h23, h33])
  have c13 := pos (f := fun w => ((1 + w.1) + (3 + w.2.2)) * (√(h11 w.1 w.2.1 w.2.2)
    * √(h33 w.1 w.2.1 w.2.2) - h13 w.1 w.2.1 w.2.2) + (h1 w.1 w.2.1 w.2.2 + h3 w.1 w.2.1 w.2.2))
    (by fun_prop) (by norm_num [h1, h3, h11, h13, h33])
  have r12 : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ (3 + w.1 + w.2.1) ^ 2
      * (h11 w.1 w.2.1 w.2.2 * h22 w.1 w.2.1 w.2.2)
      - ((3 + w.1 + w.2.1) * h12 w.1 w.2.1 w.2.2
        - (h1 w.1 w.2.1 w.2.2 + h2 w.1 w.2.1 w.2.2)) ^ 2 := by
    have m1 := pos (f := fun w => q1211 w.1 w.2.1 w.2.2) (by fun_prop) (by norm_num [q1211])
    have m2 := pos (f := fun w => 4 * q1211 w.1 w.2.1 w.2.2 * q1222 w.1 w.2.1 w.2.2
      - q1212 w.1 w.2.1 w.2.2 ^ 2) (by fun_prop) (by norm_num [q1211, q1212, q1213, q1222, q1223, q1233])
    have m3 := pos (f := fun w => 4 * (4 * q1211 w.1 w.2.1 w.2.2 * q1222 w.1 w.2.1 w.2.2
      - q1212 w.1 w.2.1 w.2.2 ^ 2) * (4 * q1211 w.1 w.2.1 w.2.2 * q1233 w.1 w.2.1 w.2.2
      - q1213 w.1 w.2.1 w.2.2 ^ 2) - (4 * q1211 w.1 w.2.1 w.2.2 * q1223 w.1 w.2.1 w.2.2
      - 2 * q1212 w.1 w.2.1 w.2.2 * q1213 w.1 w.2.1 w.2.2) ^ 2) (by fun_prop) (by norm_num [q1211, q1212, q1213, q1222, q1223, q1233])
    filter_upwards [m1, m2, m3] with w m1 m2 m3
    rw [p12_eq]
    exact quad3_nonneg _ _ _ m1 m2 m3
  have r23 : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ (5 + w.2.1 + w.2.2) ^ 2
      * (h22 w.1 w.2.1 w.2.2 * h33 w.1 w.2.1 w.2.2)
      - ((5 + w.2.1 + w.2.2) * h23 w.1 w.2.1 w.2.2
        - (h2 w.1 w.2.1 w.2.2 + h3 w.1 w.2.1 w.2.2)) ^ 2 := by
    have m1 := pos (f := fun w => q2311 w.1 w.2.1 w.2.2) (by fun_prop) (by norm_num [q2311])
    have m2 := pos (f := fun w => 4 * q2311 w.1 w.2.1 w.2.2 * q2322 w.1 w.2.1 w.2.2
      - q2312 w.1 w.2.1 w.2.2 ^ 2) (by fun_prop) (by norm_num [q2311, q2312, q2313, q2322, q2323, q2333])
    have m3 := pos (f := fun w => 4 * (4 * q2311 w.1 w.2.1 w.2.2 * q2322 w.1 w.2.1 w.2.2
      - q2312 w.1 w.2.1 w.2.2 ^ 2) * (4 * q2311 w.1 w.2.1 w.2.2 * q2333 w.1 w.2.1 w.2.2
      - q2313 w.1 w.2.1 w.2.2 ^ 2) - (4 * q2311 w.1 w.2.1 w.2.2 * q2323 w.1 w.2.1 w.2.2
      - 2 * q2312 w.1 w.2.1 w.2.2 * q2313 w.1 w.2.1 w.2.2) ^ 2) (by fun_prop) (by norm_num [q2311, q2312, q2313, q2322, q2323, q2333])
    filter_upwards [m1, m2, m3] with w m1 m2 m3
    rw [p23_eq]
    exact quad3_nonneg _ _ _ m1 m2 m3
  filter_upwards [e1, e2, e3, p1, p2, p3, a12, a13, a23, b12, b13, b23, c13, r12, r23]
    with w e1 e2 e3 p1 p2 p3 a12 a13 a23 b12 b13 b23 c13 r12 r23
  exact ⟨e1, e2, e3, p1, p2, p3, a12, a13, a23, b12, b13, b23, c13, r12, r23⟩

/-- Pure algebra: a form with cross terms `A x + α |x|` dominated by a square. -/
lemma form_nonneg {s1 s2 s3 p1 p2 p3 A12 A13 A23 α12 α13 α23 : ℝ}
    (h12 : s1 * s2 ≤ A12 + α12) (h13 : s1 * s3 ≤ A13 + α13) (h23 : s2 * s3 ≤ A23 + α23)
    (k12 : A12 - α12 ≤ s1 * s2) (k13 : A13 - α13 ≤ s1 * s3) (k23 : A23 - α23 ≤ s2 * s3) :
    0 ≤ s1 ^ 2 * p1 ^ 2 + s2 ^ 2 * p2 ^ 2 + s3 ^ 2 * p3 ^ 2
      + 2 * (A12 * (p1 * p2) + α12 * |p1 * p2|) + 2 * (A13 * (p1 * p3) + α13 * |p1 * p3|)
      + 2 * (A23 * (p2 * p3) + α23 * |p2 * p3|) := by
  have key : ∀ {s A α : ℝ} (x : ℝ), s ≤ A + α → A - α ≤ s → s * x ≤ A * x + α * |x| := by
    intro s A α x h1 h2
    rcases abs_cases x with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> nlinarith
  have a := key (p1 * p2) h12 k12
  have b := key (p1 * p3) h13 k13
  have c := key (p2 * p3) h23 k23
  nlinarith [sq_nonneg (s1 * p1 + s2 * p2 + s3 * p3)]

lemma uu_ge (a b : Fin 3 → ℝ) (i j : Fin 3) : 2 * |a i * b i * (a j * b j)| ≤ uu a b i j := by
  have e : a i * b i * (a j * b j) = (a i * b j) * (a j * b i) := by ring
  rw [e, abs_mul, uu, ← sq_abs (a i * b j), ← sq_abs (a j * b i)]
  nlinarith [sq_nonneg (|a i * b j| - |a j * b i|)]

/-- One pair of indices: bounds for `α` and `h_ij + β`. -/
lemma pair_term {li lj hi hj : ℝ} (hl : 0 < li) (hlt : li < lj) (u x : ℝ) :
    hi * ((li * u + 2 * lj * x) / (li ^ 2 - lj ^ 2)) + hj * ((lj * u + 2 * li * x) / (lj ^ 2 - li ^ 2))
      = ((hj + hi) / (lj + li) + (hj - hi) / (lj - li)) / 2 * u
        + ((hj - hi) / (lj - li) - (hj + hi) / (lj + li)) * x := by
  have a : lj - li ≠ 0 := by linarith
  have b : lj + li ≠ 0 := by linarith
  have c : li ^ 2 - lj ^ 2 ≠ 0 := by
    rw [show li ^ 2 - lj ^ 2 = -((lj - li) * (lj + li)) by ring]
    exact neg_ne_zero.2 (mul_ne_zero a b)
  have d : lj ^ 2 - li ^ 2 = -(li ^ 2 - lj ^ 2) := by ring
  rw [d]
  have c' : li ^ 2 - lj ^ 2 = -((lj - li) * (lj + li)) := by ring
  rw [c']
  field_simp
  ring

/-- The second coefficient of `h (lam F - (1,2,3))` along any rank-one line is nonnegative. -/
theorem second_coeff_nonneg {x y z : ℝ} (g : Good x y z) (a b : Fin 3 → ℝ) :
    0 ≤ h1 x y z * mm (1 + x) (2 + y) (3 + z) (a 0 * b 0) (a 1 * b 1) (a 2 * b 2)
          (uu a b 0 1) (uu a b 0 2)
      + h2 x y z * mm (2 + y) (1 + x) (3 + z) (a 1 * b 1) (a 0 * b 0) (a 2 * b 2)
          (uu a b 0 1) (uu a b 1 2)
      + h3 x y z * mm (3 + z) (1 + x) (2 + y) (a 2 * b 2) (a 0 * b 0) (a 1 * b 1)
          (uu a b 0 2) (uu a b 1 2)
      + (1 / 2 * (h11 x y z * (a 0 * b 0) ^ 2 + h22 x y z * (a 1 * b 1) ^ 2
          + h33 x y z * (a 2 * b 2) ^ 2)
        + h12 x y z * (a 0 * b 0 * (a 1 * b 1)) + h13 x y z * (a 0 * b 0 * (a 2 * b 2))
        + h23 x y z * (a 1 * b 1 * (a 2 * b 2))) := by
  obtain ⟨hx, hy, hz, q1, q2, q3, a12, a13, a23, b12, b13, b23, c13, c12, c23⟩ := g
  have hx' := abs_lt.1 hx; have hy' := abs_lt.1 hy; have hz' := abs_lt.1 hz
  have u12 := uu_ge a b 0 1; have u13 := uu_ge a b 0 2; have u23 := uu_ge a b 1 2
  have s1 := Real.sq_sqrt q1.le; have s2 := Real.sq_sqrt q2.le; have s3 := Real.sq_sqrt q3.le
  have n1 := Real.sqrt_nonneg (h11 x y z); have n2 := Real.sqrt_nonneg (h22 x y z)
  have n3 := Real.sqrt_nonneg (h33 x y z)
  have c12' : (3 + x + y) * h12 x y z - (h1 x y z + h2 x y z)
      ≤ (3 + x + y) * (√(h11 x y z) * √(h22 x y z)) := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (by linarith [hx'.1, hy'.1]) (mul_nonneg n1 n2))).2
    rw [mul_pow, mul_pow, s1, s2]; linarith
  have c23' : (5 + y + z) * h23 x y z - (h2 x y z + h3 x y z)
      ≤ (5 + y + z) * (√(h22 x y z) * √(h33 x y z)) := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (by linarith [hz'.1, hy'.1]) (mul_nonneg n2 n3))).2
    rw [mul_pow, mul_pow, s2, s3]; linarith
  clear c12 c23
  rw [← s1, ← s2, ← s3]
  generalize √(h11 x y z) = S1 at *
  generalize √(h22 x y z) = S2 at *
  generalize √(h33 x y z) = S3 at *
  generalize h1 x y z = H1 at *
  generalize h2 x y z = H2 at *
  generalize h3 x y z = H3 at *
  generalize h12 x y z = H12 at *
  generalize h13 x y z = H13 at *
  generalize h23 x y z = H23 at *
  generalize uu a b 0 1 = U12 at *
  generalize uu a b 0 2 = U13 at *
  generalize uu a b 1 2 = U23 at *
  generalize a 0 * b 0 = P1 at *
  generalize a 1 * b 1 = P2 at *
  generalize a 2 * b 2 = P3 at *
  rw [show 3 + x + y = (2 + y) + (1 + x) by ring] at c12'
  rw [show 5 + y + z = (3 + z) + (2 + y) by ring] at c23'
  have L1 : 0 < 1 + x := by linarith [hx'.1]
  have L12 : 1 + x < 2 + y := by linarith [hx'.2, hy'.1]
  have L23 : 2 + y < 3 + z := by linarith [hy'.2, hz'.1]
  clear hx hy hz hx' hy' hz' q1 q2 q3 s1 s2 s3
  generalize 1 + x = l1 at *
  generalize 2 + y = l2 at *
  generalize 3 + z = l3 at *
  have t12 := pair_term (hi := H1) (hj := H2) L1 L12 U12 (P1 * P2)
  have t13 := pair_term (hi := H1) (hj := H3) L1 (L12.trans L23) U13 (P1 * P3)
  have t23 := pair_term (hi := H2) (hj := H3) (L1.trans L12) L23 U23 (P2 * P3)
  have D12 : 0 < l2 - l1 := by linarith
  have D13 : 0 < l3 - l1 := by linarith
  have D23 : 0 < l3 - l2 := by linarith
  have T12 : 0 < l2 + l1 := by linarith
  have T13 : 0 < l3 + l1 := by linarith
  have T23 : 0 < l3 + l2 := by linarith
  -- α ≥ 0
  have al : ∀ {li lj hi hj : ℝ}, 0 < lj - li → 0 < lj + li → 0 < lj * hj - li * hi →
      0 ≤ (hj + hi) / (lj + li) + (hj - hi) / (lj - li) := by
    intro li lj hi hj h1 h2 h3
    have : (hj + hi) / (lj + li) + (hj - hi) / (lj - li)
        = 2 * (lj * hj - li * hi) / ((lj + li) * (lj - li)) := by
      field_simp; ring
    rw [this]; positivity
  have al12 := al D12 T12 a12
  have al13 := al D13 T13 a13
  have al23 := al D23 T23 a23
  have F := form_nonneg (s1 := S1) (s2 := S2) (s3 := S3) (p1 := P1) (p2 := P2) (p3 := P3)
    (A12 := H12 + ((H2 - H1) / (l2 - l1) - (H2 + H1) / (l2 + l1)) / 2)
    (A13 := H13 + ((H3 - H1) / (l3 - l1) - (H3 + H1) / (l3 + l1)) / 2)
    (A23 := H23 + ((H3 - H2) / (l3 - l2) - (H3 + H2) / (l3 + l2)) / 2)
    (α12 := ((H2 + H1) / (l2 + l1) + (H2 - H1) / (l2 - l1)) / 2)
    (α13 := ((H3 + H1) / (l3 + l1) + (H3 - H1) / (l3 - l1)) / 2)
    (α23 := ((H3 + H2) / (l3 + l2) + (H3 - H2) / (l3 - l2)) / 2)
    (by have : S1 * S2 - H12 ≤ (H2 - H1) / (l2 - l1) := by rw [le_div_iff₀ D12]; linarith
        linarith)
    (by have : S1 * S3 - H13 ≤ (H3 - H1) / (l3 - l1) := by rw [le_div_iff₀ D13]; linarith
        linarith)
    (by have : S2 * S3 - H23 ≤ (H3 - H2) / (l3 - l2) := by rw [le_div_iff₀ D23]; linarith
        linarith)
    (by have : H12 - S1 * S2 ≤ (H2 + H1) / (l2 + l1) := by rw [le_div_iff₀ T12]; linarith
        linarith)
    (by have : H13 - S1 * S3 ≤ (H3 + H1) / (l3 + l1) := by rw [le_div_iff₀ T13]; linarith
        linarith)
    (by have : H23 - S2 * S3 ≤ (H3 + H2) / (l3 + l2) := by rw [le_div_iff₀ T23]; linarith
        linarith)
  have w12 := mul_le_mul_of_nonneg_left u12 al12
  have w13 := mul_le_mul_of_nonneg_left u13 al13
  have w23 := mul_le_mul_of_nonneg_left u23 al23
  simp only [mm]
  rw [show P2 * P1 = P1 * P2 by ring, show P3 * P1 = P1 * P3 by ring,
    show P3 * P2 = P2 * P3 by ring]
  linarith

end Morrey
