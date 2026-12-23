import Mathlib
import Morrey.Shear
import Morrey.JetE
import Morrey.Defs

/-! # Fourth-order expansion of the energy

Generated; every identity is checked by Lean (`ring`, `linear_combination`). -/

open Matrix

namespace Morrey

noncomputable def uP (x y z : ℝ) : ℝ :=
  (-(1)) * z + (304) * y + (-(1)) * x + (5/6) * z ^ 2 + (-(78128/255)) * y * z + (392768/15) * y ^ 2 + (-(64/255)) * x * z + (-(78128/255)) * x * y + (5/6) * x ^ 2 + (3192/17) * y * z ^ 2 + (-(23104)) * y ^ 2 * z + (-(4/17)) * x * z ^ 2 + (-(3648/85)) * x * y * z + (-(23104)) * x * y ^ 2 + (-(4/17)) * x ^ 2 * z + (3192/17) * x ^ 2 * y + (57760/3) * y ^ 2 * z ^ 2 + (1216/17) * x * y * z ^ 2 + (-(1478656/255)) * x * y ^ 2 * z + (20/51) * x ^ 2 * z ^ 2 + (1216/17) * x ^ 2 * y * z + (57760/3) * x ^ 2 * y ^ 2 + (-(92416/17)) * x * y ^ 2 * z ^ 2 + (-(6080/51)) * x ^ 2 * y * z ^ 2 + (-(92416/17)) * x ^ 2 * y ^ 2 * z + (462080/51) * x ^ 2 * y ^ 2 * z ^ 2
noncomputable def vP (x y z : ℝ) : ℝ :=
  (-(1)) * z + (1) * x + (5/6) * z ^ 2 + (-(5168/15)) * y * z + (5168/15) * x * y + (-(5/6)) * x ^ 2 + (1976/9) * y * z ^ 2 + (-(6677056/225)) * y ^ 2 * z + (-(4/9)) * x * z ^ 2 + (6677056/225) * x * y ^ 2 + (4/9) * x ^ 2 * z + (-(1976/9)) * x ^ 2 * y + (196384/15) * y ^ 2 * z ^ 2 + (-(196384/15)) * x ^ 2 * y ^ 2 + (92416/9) * x * y ^ 2 * z ^ 2 + (-(92416/9)) * x ^ 2 * y ^ 2 * z

lemma frobSq_gradU (x y z : ℝ) : frobSq (gradU x y z) =
    (-(30)) * z + (4845) * y + (-(15/8)) * x + (25) * z ^ 2 + (-(9728)) * y * z + (417316) * y ^ 2 + (-(4)) * x * z + (-(38)) * x * y + (25/16) * x ^ 2 + (6080) * y * z ^ 2 + (-(785536)) * y ^ 2 * z + (-(10)) * x * z ^ 2 + (-(684)) * x * y * z + (49096) * x * y ^ 2 + (5/2) * x ^ 2 * z + (-(95)) * x ^ 2 * y + (490960) * y ^ 2 * z ^ 2 + (1140) * x * y * z ^ 2 + (-(92416)) * x * y ^ 2 * z + (25/4) * x ^ 2 * z ^ 2 + (1140) * x ^ 2 * y * z + (122740) * x ^ 2 * y ^ 2 + (57760) * x * y ^ 2 * z ^ 2 + (-(1900)) * x ^ 2 * y * z ^ 2 + (-(231040)) * x ^ 2 * y ^ 2 * z + (144400) * x ^ 2 * y ^ 2 * z ^ 2 + 273 / 16 := by
  simp [gradU, frobSq, F0, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_three, diagonal_apply,
    Matrix.one_apply, c1, b1, c2, b2, c4, b4]
  ring

lemma frobSq_gradV (x y z : ℝ) : frobSq (gradV x y z) =
    (-(15/8)) * z + (4845) * y + (-(30)) * x + (25/16) * z ^ 2 + (-(38)) * y * z + (417316) * y ^ 2 + (-(4)) * x * z + (-(9728)) * x * y + (25) * x ^ 2 + (-(95)) * y * z ^ 2 + (49096) * y ^ 2 * z + (5/2) * x * z ^ 2 + (-(684)) * x * y * z + (-(785536)) * x * y ^ 2 + (-(10)) * x ^ 2 * z + (6080) * x ^ 2 * y + (122740) * y ^ 2 * z ^ 2 + (1140) * x * y * z ^ 2 + (-(92416)) * x * y ^ 2 * z + (25/4) * x ^ 2 * z ^ 2 + (1140) * x ^ 2 * y * z + (490960) * x ^ 2 * y ^ 2 + (-(231040)) * x * y ^ 2 * z ^ 2 + (-(1900)) * x ^ 2 * y * z ^ 2 + (57760) * x ^ 2 * y ^ 2 * z + (144400) * x ^ 2 * y ^ 2 * z ^ 2 + 273 / 16 := by
  simp [gradV, frobSq, F0, Matrix.mul_apply, vecMulVec_apply, Fin.sum_univ_three, diagonal_apply,
    Matrix.one_apply, c1, b1, c2, b2, c4, b4]
  ring

theorem uF_gradU (x y z : ℝ) : uF (gradU x y z) = uP x y z := by
  rw [uF, adjugate_gradU, frobSq_gradU, frobSq_gradV, uu, uP]; ring

theorem vF_gradU (x y z : ℝ) : vF (gradU x y z) = vP x y z := by
  rw [vF, adjugate_gradU, frobSq_gradU, frobSq_gradV, vv, vP]; ring

section expansion
variable {Ω : Type*} {x y z : ℝ → Ω → ℝ} {a b q t : Ω → ℝ}

theorem jet_uP (hx : JE x (fun _ => 0) a (fun _ => 0) b (fun _ => 0))
    (hy : JE y (fun _ => 0) (fun _ => 0) q (fun _ => 0) (fun _ => 0))
    (hz : JE z (fun _ => 0) t (fun _ => 0) (fun _ => 0) (fun _ => 0)) :
    JE (fun ε w => uP (x ε w) (y ε w) (z ε w)) (fun _ => 0) (fun w => (-(1)) * (t w) + (-(1)) * (a w)) (fun w => (304) * (q w) + (5/6) * (t w) ^ 2 + (-(64/255)) * (a w) * (t w) + (5/6) * (a w) ^ 2) (fun w => (-(1)) * (b w) + (-(78128/255)) * (q w) * (t w) + (-(78128/255)) * (a w) * (q w) + (-(4/17)) * (a w) * (t w) ^ 2 + (-(4/17)) * (a w) ^ 2 * (t w)) (fun w => (392768/15) * (q w) ^ 2 + (-(64/255)) * (b w) * (t w) + (5/3) * (a w) * (b w) + (3192/17) * (q w) * (t w) ^ 2 + (-(3648/85)) * (a w) * (q w) * (t w) + (3192/17) * (a w) ^ 2 * (q w) + (20/51) * (a w) ^ 2 * (t w) ^ 2) := by
  have h002 : JE (fun ε w => z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun w => (1) * (t w) ^ 2) (fun _ => 0) (fun _ => 0) :=
    (hz.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h011 : JE (fun ε w => y ε w ^ 1 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (q w) * (t w)) (fun _ => 0) :=
    (hy.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h020 : JE (fun ε w => y ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (q w) ^ 2) :=
    (hy.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h101 : JE (fun ε w => x ε w ^ 1 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) * (t w)) (fun _ => 0) (fun w => (1) * (b w) * (t w)) :=
    (hx.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h110 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) * (q w)) (fun _ => 0) :=
    (hx.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h200 : JE (fun ε w => x ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) ^ 2) (fun _ => 0) (fun w => (2) * (a w) * (b w)) :=
    (hx.mul hx).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h012 : JE (fun ε w => y ε w ^ 1 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (q w) * (t w) ^ 2) :=
    (h011.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h021 : JE (fun ε w => y ε w ^ 2 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h020.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h102 : JE (fun ε w => x ε w ^ 1 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) * (t w) ^ 2) (fun _ => 0) :=
    (h101.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h111 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 1 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) * (q w) * (t w)) :=
    (h110.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h120 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h110.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h201 : JE (fun ε w => x ε w ^ 2 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) ^ 2 * (t w)) (fun _ => 0) :=
    (h200.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h210 : JE (fun ε w => x ε w ^ 2 * y ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) ^ 2 * (q w)) :=
    (h200.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h022 : JE (fun ε w => y ε w ^ 2 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h021.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h112 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 1 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h111.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h121 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 2 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h120.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h202 : JE (fun ε w => x ε w ^ 2 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) ^ 2 * (t w) ^ 2) :=
    (h201.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h211 : JE (fun ε w => x ε w ^ 2 * y ε w ^ 1 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h210.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h220 : JE (fun ε w => x ε w ^ 2 * y ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h210.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h122 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 2 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h121.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h212 : JE (fun ε w => x ε w ^ 2 * y ε w ^ 1 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h211.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h221 : JE (fun ε w => x ε w ^ 2 * y ε w ^ 2 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h220.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h222 : JE (fun ε w => x ε w ^ 2 * y ε w ^ 2 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h221.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B0 : JE (fun ε w => (-1) * (z ε w ^ 1) + (304) * (y ε w ^ 1) + (-1) * (x ε w ^ 1) + (5/6) * (z ε w ^ 2) + (-78128/255) * (y ε w ^ 1 * z ε w ^ 1)) (fun _ => 0) (fun w => (-(1)) * (t w) + (-(1)) * (a w)) (fun w => (304) * (q w) + (5/6) * (t w) ^ 2) (fun w => (-(1)) * (b w) + (-(78128/255)) * (q w) * (t w)) (fun _ => 0) :=
    ((((((JE.const (Ω := Ω) (-1)).mul hz).add ((JE.const (Ω := Ω) (304)).mul hy)).add ((JE.const (Ω := Ω) (-1)).mul hx)).add ((JE.const (Ω := Ω) (5/6)).mul h002)).add ((JE.const (Ω := Ω) (-78128/255)).mul h011)).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B1 : JE (fun ε w => (392768/15) * (y ε w ^ 2) + (-64/255) * (x ε w ^ 1 * z ε w ^ 1) + (-78128/255) * (x ε w ^ 1 * y ε w ^ 1) + (5/6) * (x ε w ^ 2) + (3192/17) * (y ε w ^ 1 * z ε w ^ 2)) (fun _ => 0) (fun _ => 0) (fun w => (-(64/255)) * (a w) * (t w) + (5/6) * (a w) ^ 2) (fun w => (-(78128/255)) * (a w) * (q w)) (fun w => (392768/15) * (q w) ^ 2 + (-(64/255)) * (b w) * (t w) + (5/3) * (a w) * (b w) + (3192/17) * (q w) * (t w) ^ 2) :=
    ((((((JE.const (Ω := Ω) (392768/15)).mul h020).add ((JE.const (Ω := Ω) (-64/255)).mul h101)).add ((JE.const (Ω := Ω) (-78128/255)).mul h110)).add ((JE.const (Ω := Ω) (5/6)).mul h200)).add ((JE.const (Ω := Ω) (3192/17)).mul h012)).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B2 : JE (fun ε w => (-23104) * (y ε w ^ 2 * z ε w ^ 1) + (-4/17) * (x ε w ^ 1 * z ε w ^ 2) + (-3648/85) * (x ε w ^ 1 * y ε w ^ 1 * z ε w ^ 1) + (-23104) * (x ε w ^ 1 * y ε w ^ 2) + (-4/17) * (x ε w ^ 2 * z ε w ^ 1)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (-(4/17)) * (a w) * (t w) ^ 2 + (-(4/17)) * (a w) ^ 2 * (t w)) (fun w => (-(3648/85)) * (a w) * (q w) * (t w)) :=
    ((((((JE.const (Ω := Ω) (-23104)).mul h021).add ((JE.const (Ω := Ω) (-4/17)).mul h102)).add ((JE.const (Ω := Ω) (-3648/85)).mul h111)).add ((JE.const (Ω := Ω) (-23104)).mul h120)).add ((JE.const (Ω := Ω) (-4/17)).mul h201)).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B3 : JE (fun ε w => (3192/17) * (x ε w ^ 2 * y ε w ^ 1) + (57760/3) * (y ε w ^ 2 * z ε w ^ 2) + (1216/17) * (x ε w ^ 1 * y ε w ^ 1 * z ε w ^ 2) + (-1478656/255) * (x ε w ^ 1 * y ε w ^ 2 * z ε w ^ 1) + (20/51) * (x ε w ^ 2 * z ε w ^ 2)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (3192/17) * (a w) ^ 2 * (q w) + (20/51) * (a w) ^ 2 * (t w) ^ 2) :=
    ((((((JE.const (Ω := Ω) (3192/17)).mul h210).add ((JE.const (Ω := Ω) (57760/3)).mul h022)).add ((JE.const (Ω := Ω) (1216/17)).mul h112)).add ((JE.const (Ω := Ω) (-1478656/255)).mul h121)).add ((JE.const (Ω := Ω) (20/51)).mul h202)).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B4 : JE (fun ε w => (1216/17) * (x ε w ^ 2 * y ε w ^ 1 * z ε w ^ 1) + (57760/3) * (x ε w ^ 2 * y ε w ^ 2) + (-92416/17) * (x ε w ^ 1 * y ε w ^ 2 * z ε w ^ 2) + (-6080/51) * (x ε w ^ 2 * y ε w ^ 1 * z ε w ^ 2) + (-92416/17) * (x ε w ^ 2 * y ε w ^ 2 * z ε w ^ 1)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ((((((JE.const (Ω := Ω) (1216/17)).mul h211).add ((JE.const (Ω := Ω) (57760/3)).mul h220)).add ((JE.const (Ω := Ω) (-92416/17)).mul h122)).add ((JE.const (Ω := Ω) (-6080/51)).mul h212)).add ((JE.const (Ω := Ω) (-92416/17)).mul h221)).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B5 : JE (fun ε w => (462080/51) * (x ε w ^ 2 * y ε w ^ 2 * z ε w ^ 2)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ((JE.const (Ω := Ω) (462080/51)).mul h222).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  exact (((((B0.add B1).add B2).add B3).add B4).add B5).congr (fun ε w => by simp only [uP]; ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)

theorem jet_vP (hx : JE x (fun _ => 0) a (fun _ => 0) b (fun _ => 0))
    (hy : JE y (fun _ => 0) (fun _ => 0) q (fun _ => 0) (fun _ => 0))
    (hz : JE z (fun _ => 0) t (fun _ => 0) (fun _ => 0) (fun _ => 0)) :
    JE (fun ε w => vP (x ε w) (y ε w) (z ε w)) (fun _ => 0) (fun w => (-(1)) * (t w) + (1) * (a w)) (fun w => (5/6) * (t w) ^ 2 + (-(5/6)) * (a w) ^ 2) (fun w => (1) * (b w) + (-(5168/15)) * (q w) * (t w) + (5168/15) * (a w) * (q w) + (-(4/9)) * (a w) * (t w) ^ 2 + (4/9) * (a w) ^ 2 * (t w)) (fun w => (-(5/3)) * (a w) * (b w) + (1976/9) * (q w) * (t w) ^ 2 + (-(1976/9)) * (a w) ^ 2 * (q w)) := by
  have h002 : JE (fun ε w => z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun w => (1) * (t w) ^ 2) (fun _ => 0) (fun _ => 0) :=
    (hz.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h011 : JE (fun ε w => y ε w ^ 1 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (q w) * (t w)) (fun _ => 0) :=
    (hy.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h110 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) * (q w)) (fun _ => 0) :=
    (hx.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h200 : JE (fun ε w => x ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) ^ 2) (fun _ => 0) (fun w => (2) * (a w) * (b w)) :=
    (hx.mul hx).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h012 : JE (fun ε w => y ε w ^ 1 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (q w) * (t w) ^ 2) :=
    (h011.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h020 : JE (fun ε w => y ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (q w) ^ 2) :=
    (hy.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h021 : JE (fun ε w => y ε w ^ 2 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h020.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h101 : JE (fun ε w => x ε w ^ 1 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) * (t w)) (fun _ => 0) (fun w => (1) * (b w) * (t w)) :=
    (hx.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h102 : JE (fun ε w => x ε w ^ 1 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) * (t w) ^ 2) (fun _ => 0) :=
    (h101.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h120 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h110.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h201 : JE (fun ε w => x ε w ^ 2 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) ^ 2 * (t w)) (fun _ => 0) :=
    (h200.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h210 : JE (fun ε w => x ε w ^ 2 * y ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (1) * (a w) ^ 2 * (q w)) :=
    (h200.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h022 : JE (fun ε w => y ε w ^ 2 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h021.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h220 : JE (fun ε w => x ε w ^ 2 * y ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h210.mul hy).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h121 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 2 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h120.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h122 : JE (fun ε w => x ε w ^ 1 * y ε w ^ 2 * z ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h121.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h221 : JE (fun ε w => x ε w ^ 2 * y ε w ^ 2 * z ε w ^ 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    (h220.mul hz).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B0 : JE (fun ε w => (-1) * (z ε w ^ 1) + (1) * (x ε w ^ 1) + (5/6) * (z ε w ^ 2) + (-5168/15) * (y ε w ^ 1 * z ε w ^ 1) + (5168/15) * (x ε w ^ 1 * y ε w ^ 1)) (fun _ => 0) (fun w => (-(1)) * (t w) + (1) * (a w)) (fun w => (5/6) * (t w) ^ 2) (fun w => (1) * (b w) + (-(5168/15)) * (q w) * (t w) + (5168/15) * (a w) * (q w)) (fun _ => 0) :=
    ((((((JE.const (Ω := Ω) (-1)).mul hz).add ((JE.const (Ω := Ω) (1)).mul hx)).add ((JE.const (Ω := Ω) (5/6)).mul h002)).add ((JE.const (Ω := Ω) (-5168/15)).mul h011)).add ((JE.const (Ω := Ω) (5168/15)).mul h110)).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B1 : JE (fun ε w => (-5/6) * (x ε w ^ 2) + (1976/9) * (y ε w ^ 1 * z ε w ^ 2) + (-6677056/225) * (y ε w ^ 2 * z ε w ^ 1) + (-4/9) * (x ε w ^ 1 * z ε w ^ 2) + (6677056/225) * (x ε w ^ 1 * y ε w ^ 2)) (fun _ => 0) (fun _ => 0) (fun w => (-(5/6)) * (a w) ^ 2) (fun w => (-(4/9)) * (a w) * (t w) ^ 2) (fun w => (-(5/3)) * (a w) * (b w) + (1976/9) * (q w) * (t w) ^ 2) :=
    ((((((JE.const (Ω := Ω) (-5/6)).mul h200).add ((JE.const (Ω := Ω) (1976/9)).mul h012)).add ((JE.const (Ω := Ω) (-6677056/225)).mul h021)).add ((JE.const (Ω := Ω) (-4/9)).mul h102)).add ((JE.const (Ω := Ω) (6677056/225)).mul h120)).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B2 : JE (fun ε w => (4/9) * (x ε w ^ 2 * z ε w ^ 1) + (-1976/9) * (x ε w ^ 2 * y ε w ^ 1) + (196384/15) * (y ε w ^ 2 * z ε w ^ 2) + (-196384/15) * (x ε w ^ 2 * y ε w ^ 2) + (92416/9) * (x ε w ^ 1 * y ε w ^ 2 * z ε w ^ 2)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => (4/9) * (a w) ^ 2 * (t w)) (fun w => (-(1976/9)) * (a w) ^ 2 * (q w)) :=
    ((((((JE.const (Ω := Ω) (4/9)).mul h201).add ((JE.const (Ω := Ω) (-1976/9)).mul h210)).add ((JE.const (Ω := Ω) (196384/15)).mul h022)).add ((JE.const (Ω := Ω) (-196384/15)).mul h220)).add ((JE.const (Ω := Ω) (92416/9)).mul h122)).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have B3 : JE (fun ε w => (-92416/9) * (x ε w ^ 2 * y ε w ^ 2 * z ε w ^ 1)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    ((JE.const (Ω := Ω) (-92416/9)).mul h221).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  exact (((B0.add B1).add B2).add B3).congr (fun ε w => by simp only [vP]; ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)

variable {U V : ℝ → Ω → ℝ} {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : Ω → ℝ}

theorem jet_G (hu : JE U (fun _ => 0) u₁ u₂ u₃ u₄) (hv : JE V (fun _ => 0) v₁ v₂ v₃ v₄) :
    JE (fun ε w => G (U ε w) (V ε w)) (fun _ => 0) (fun w => 255 / 8 * u₁ w)
      (fun w => 255 / 8 * u₂ w - 2311 / 256 * u₁ w ^ 2 - 4489 / 256 * v₁ w ^ 2)
      (fun w => 255 / 8 * u₃ w - 2311 / 256 * (2 * u₁ w * u₂ w) - 4489 / 256 * (2 * v₁ w * v₂ w)
        + 589471 / 130560 * u₁ w ^ 3 + 5190529 / 130560 * (u₁ w * v₁ w ^ 2))
      (fun w => 255 / 8 * u₄ w - 2311 / 256 * (2 * u₁ w * u₃ w + u₂ w ^ 2)
        - 4489 / 256 * (2 * v₁ w * v₃ w + v₂ w ^ 2) + 589471 / 130560 * (3 * u₁ w ^ 2 * u₂ w)
        + 5190529 / 130560 * (u₂ w * v₁ w ^ 2 + 2 * u₁ w * v₁ w * v₂ w) + 18 * u₁ w ^ 4) := by
  have huu : JE (fun ε w => U ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun w => u₁ w ^ 2)
      (fun w => 2 * u₁ w * u₂ w) (fun w => 2 * u₁ w * u₃ w + u₂ w ^ 2) :=
    (hu.mul hu).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have hvv : JE (fun ε w => V ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun w => v₁ w ^ 2)
      (fun w => 2 * v₁ w * v₂ w) (fun w => 2 * v₁ w * v₃ w + v₂ w ^ 2) :=
    (hv.mul hv).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h3 : JE (fun ε w => U ε w ^ 3) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => u₁ w ^ 3)
      (fun w => 3 * u₁ w ^ 2 * u₂ w) := (huu.mul hu).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h4 : JE (fun ε w => U ε w ^ 4) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun w => u₁ w ^ 4) := (h3.mul hu).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have h12 : JE (fun ε w => U ε w * V ε w ^ 2) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun w => u₁ w * v₁ w ^ 2) (fun w => u₂ w * v₁ w ^ 2 + 2 * u₁ w * v₁ w * v₂ w) :=
    (hu.mul hvv).congr (fun ε w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring) (fun w => by ring)
  have := (((((JE.const (Ω := Ω) (255 / 8)).mul hu).add ((JE.const (-(2311 / 256))).mul huu)).add
    ((JE.const (-(4489 / 256))).mul hvv)).add ((JE.const (589471 / 130560)).mul h3)).add
    (((JE.const (5190529 / 130560)).mul h12).add ((JE.const 18).mul h4))
  exact this.congr (fun ε w => by simp only [G]; ring) (fun w => by ring) (fun w => by ring)
    (fun w => by ring) (fun w => by ring) (fun w => by ring)
end expansion

end Morrey
