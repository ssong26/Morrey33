import Mathlib
import Morrey.RankOne

/-! # The energy density -/

open Matrix

namespace Morrey

/-- The polynomial `G(u,v)`. -/
noncomputable def G (u v : ℝ) : ℝ :=
  255 / 8 * u - 2311 / 256 * u ^ 2 - 4489 / 256 * v ^ 2 + 589471 / 130560 * u ^ 3
    + 5190529 / 130560 * (u * v ^ 2) + 18 * u ^ 4

noncomputable def Gu (u v : ℝ) : ℝ :=
  255 / 8 - 2311 / 128 * u + 589471 / 43520 * u ^ 2 + 5190529 / 130560 * v ^ 2 + 72 * u ^ 3
noncomputable def Gv (u v : ℝ) : ℝ := -(4489 / 128) * v + 5190529 / 65280 * (u * v)
noncomputable def Guu (u : ℝ) : ℝ := -(2311 / 128) + 589471 / 21760 * u + 216 * u ^ 2
noncomputable def Guv (v : ℝ) : ℝ := 5190529 / 65280 * v
noncomputable def Gvv (u : ℝ) : ℝ := -(4489 / 128) + 5190529 / 65280 * u

/-- `u` and `v` as functions of `|F|²` and `|F⁻¹|²`. -/
noncomputable def uu (m n : ℝ) : ℝ := 8 / 255 * ((m - 273 / 16) + (n - 273 / 16))
noncomputable def vv (m n : ℝ) : ℝ := 8 / 225 * (m - n)

noncomputable def uF (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := uu (frobSq F) (frobSq (adjugate F))
noncomputable def vF (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := vv (frobSq F) (frobSq (adjugate F))

/-- Second derivative of `G(u(s),v(s))` when `|F|²`, `|F⁻¹|²` have first derivatives `p`, `q`
and quadratic coefficients `α`, `β`. -/
noncomputable def D2 (u v α β p q : ℝ) : ℝ :=
  Gu u v * (16 / 255 * (α + β)) + Gv u v * (16 / 225 * (α - β))
    + Guu u * (8 / 255 * (p + q)) ^ 2
    + 2 * Guv v * (8 / 255 * (p + q)) * (8 / 225 * (p - q))
    + Gvv u * (8 / 225 * (p - q)) ^ 2

/-- The convex comparison function. -/
noncomputable def P (r u v : ℝ) : ℝ := 255 / 8 * u + |u| + |v| - r / 8

open Classical in
/-- The spliced function. -/
noncomputable def W (r u v : ℝ) : ℝ :=
  if |u| < r ∧ |v| < r then max (G u v) (P r u v) else P r u v

/-- The stored energy. -/
noncomputable def N (r : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  max (W r (uF F) (vF F) + 20) (frobSq F - 3)

end Morrey
