import Mathlib
import Morrey.Defs
import Morrey.Jet2

/-! # Local expansion at the base stretches `(1/4, 1, 4)`

Generated step by step; every step is checked by Lean.
Coordinates: `l1 = (1+x)/4`, `l3 = 4(1+z)`, `l2 = 1/((1+x)(1+z))`; `kᵢ = 1/lᵢ`. -/

open Filter Topology

namespace Morrey

/-- Symmetric bilinear form whose diagonal is `D2` with `α = S²`, `β = T²`. -/
noncomputable def Bil (u v S T p q S' T' p' q' : ℝ) : ℝ :=
  Gu u v * (16 / 255 * (S * S' + T * T')) + Gv u v * (16 / 225 * (S * S' - T * T'))
    + Guu u * (8 / 255) ^ 2 * ((p + q) * (p' + q'))
    + Guv v * (8 / 255 * (8 / 225)) * ((p + q) * (p' - q') + (p' + q') * (p - q))
    + Gvv u * (8 / 225) ^ 2 * ((p - q) * (p' - q'))

namespace Base

noncomputable def l1 (w : ℝ × ℝ) : ℝ := (1 + w.1) / 4

lemma jet_l1 : Jet2 (fun w => l1 w) (1/4) (1/4) (0) (0) (0) (0) := by
  have h1 : Jet2 (fun w => (w.1 + (1))) (1) (1) (0) (0) (0) (0) :=
    (Jet2.fst.add (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((w.1 + (1)) * (1/4))) (1/4) (1/4) (0) (0) (0) (0) :=
    (h1.mul (Jet2.const (1/4))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h2.congr_fun fun w => ?_
  simp only [l1]; try ring

noncomputable def l3 (w : ℝ × ℝ) : ℝ := 4 * (1 + w.2)

lemma jet_l3 : Jet2 (fun w => l3 w) (4) (0) (4) (0) (0) (0) := by
  have h1 : Jet2 (fun w => (w.2 + (1))) (1) (0) (1) (0) (0) (0) :=
    (Jet2.snd.add (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((w.2 + (1)) * (4))) (4) (0) (4) (0) (0) (0) :=
    (h1.mul (Jet2.const (4))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h2.congr_fun fun w => ?_
  simp only [l3]; try ring

noncomputable def l2 (w : ℝ × ℝ) : ℝ := (1 + w.1)⁻¹ * (1 + w.2)⁻¹

lemma jet_l2 : Jet2 (fun w => l2 w) (1) ((-1)) ((-1)) (1) (1) (1) := by
  have h1 : Jet2 (fun w => ((1 + w.1)⁻¹ * (1 + w.2)⁻¹)) (1) ((-1)) ((-1)) (1) (1) (1) :=
    (Jet2.inv_one_add_fst.mul Jet2.inv_one_add_snd).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [l2]; try ring

noncomputable def k1 (w : ℝ × ℝ) : ℝ := 4 * (1 + w.1)⁻¹

lemma jet_k1 : Jet2 (fun w => k1 w) (4) ((-4)) (0) (4) (0) (0) := by
  have h1 : Jet2 (fun w => ((4) * (1 + w.1)⁻¹)) (4) ((-4)) (0) (4) (0) (0) :=
    ((Jet2.const (4)).mul Jet2.inv_one_add_fst).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [k1]; try ring

noncomputable def k3 (w : ℝ × ℝ) : ℝ := (1 + w.2)⁻¹ / 4

lemma jet_k3 : Jet2 (fun w => k3 w) (1/4) (0) ((-(1/4))) (0) (0) (1/4) := by
  have h1 : Jet2 (fun w => ((1 + w.2)⁻¹ * (1/4))) (1/4) (0) ((-(1/4))) (0) (0) (1/4) :=
    (Jet2.inv_one_add_snd.mul (Jet2.const (1/4))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [k3]; try ring

noncomputable def k2 (w : ℝ × ℝ) : ℝ := (1 + w.1) * (1 + w.2)

lemma jet_k2 : Jet2 (fun w => k2 w) (1) (1) (1) (0) (1) (0) := by
  have h1 : Jet2 (fun w => (w.1 + (1))) (1) (1) (0) (0) (0) (0) :=
    (Jet2.fst.add (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => (w.2 + (1))) (1) (0) (1) (0) (0) (0) :=
    (Jet2.snd.add (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => ((w.1 + (1)) * (w.2 + (1)))) (1) (1) (1) (0) (1) (0) :=
    (h1.mul h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h3.congr_fun fun w => ?_
  simp only [k2]; try ring

noncomputable def mm (w : ℝ × ℝ) : ℝ := l1 w ^ 2 + l2 w ^ 2 + l3 w ^ 2

lemma jet_mm : Jet2 (fun w => mm w) (273/16) ((-(15/8))) (30) (49/16) (4) (19) := by
  have h1 : Jet2 (fun w => ((l1 w) * (l1 w))) (1/16) (1/8) (0) (1/16) (0) (0) :=
    (jet_l1.mul jet_l1).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((l2 w) * (l2 w))) (1) ((-2)) ((-2)) (3) (4) (3) :=
    (jet_l2.mul jet_l2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((l1 w) * (l1 w)) + ((l2 w) * (l2 w)))) (17/16) ((-(15/8))) ((-2)) (49/16) (4) (3) :=
    (h1.add h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => ((l3 w) * (l3 w))) (16) (0) (32) (0) (0) (16) :=
    (jet_l3.mul jet_l3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((((l1 w) * (l1 w)) + ((l2 w) * (l2 w))) + ((l3 w) * (l3 w)))) (273/16) ((-(15/8))) (30) (49/16) (4) (19) :=
    (h3.add h4).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h5.congr_fun fun w => ?_
  simp only [mm]; try ring

noncomputable def nn (w : ℝ × ℝ) : ℝ := k1 w ^ 2 + k2 w ^ 2 + k3 w ^ 2

lemma jet_nn : Jet2 (fun w => nn w) (273/16) ((-30)) (15/8) (49) (4) (19/16) := by
  have h1 : Jet2 (fun w => ((k1 w) * (k1 w))) (16) ((-32)) (0) (48) (0) (0) :=
    (jet_k1.mul jet_k1).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((k2 w) * (k2 w))) (1) (2) (2) (1) (4) (1) :=
    (jet_k2.mul jet_k2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((k1 w) * (k1 w)) + ((k2 w) * (k2 w)))) (17) ((-30)) (2) (49) (4) (1) :=
    (h1.add h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => ((k3 w) * (k3 w))) (1/16) (0) ((-(1/8))) (0) (0) (3/16) :=
    (jet_k3.mul jet_k3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((((k1 w) * (k1 w)) + ((k2 w) * (k2 w))) + ((k3 w) * (k3 w)))) (273/16) ((-30)) (15/8) (49) (4) (19/16) :=
    (h3.add h4).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h5.congr_fun fun w => ?_
  simp only [nn]; try ring

noncomputable def U (w : ℝ × ℝ) : ℝ := uu (mm w) (nn w)

lemma jet_U : Jet2 (fun w => U w) (0) ((-1)) (1) (49/30) (64/255) (19/30) := by
  have h1 : Jet2 (fun w => ((mm w) + (nn w))) (273/8) ((-(255/8))) (255/8) (833/16) (8) (323/16) :=
    (jet_mm.add jet_nn).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => (((mm w) + (nn w)) + ((-(273/8))))) (0) ((-(255/8))) (255/8) (833/16) (8) (323/16) :=
    (h1.add (Jet2.const ((-(273/8))))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => ((((mm w) + (nn w)) + ((-(273/8)))) * (8/255))) (0) ((-1)) (1) (49/30) (64/255) (19/30) :=
    (h2.mul (Jet2.const (8/255))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h3.congr_fun fun w => ?_
  simp only [U, uu]; try ring

noncomputable def V (w : ℝ × ℝ) : ℝ := vv (mm w) (nn w)

lemma jet_V : Jet2 (fun w => V w) (0) (1) (1) ((-(49/30))) (0) (19/30) := by
  have h1 : Jet2 (fun w => (((-1)) * (nn w))) ((-(273/16))) (30) ((-(15/8))) ((-49)) ((-4)) ((-(19/16))) :=
    ((Jet2.const ((-1))).mul jet_nn).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((mm w) + (((-1)) * (nn w)))) (0) (225/8) (225/8) ((-(735/16))) (0) (285/16) :=
    (jet_mm.add h1).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((mm w) + (((-1)) * (nn w))) * (8/225))) (0) (1) (1) ((-(49/30))) (0) (19/30) :=
    (h2.mul (Jet2.const (8/225))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h3.congr_fun fun w => ?_
  simp only [V, vv]; try ring

lemma jet_Gu : Jet2 (fun w => Gu (U w) (V w)) (255/8) (2311/128) ((-(2311/128))) (64767/2720) (781577/16320) (455503/10880) := by
  have h1 : Jet2 (fun w => ((U w) * (U w))) (0) (0) (0) (1) ((-2)) (1) :=
    (jet_U.mul jet_U).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((U w) * ((-(2311/128))))) (0) (2311/128) ((-(2311/128))) ((-(113239/3840))) ((-(2311/510))) ((-(43909/3840))) :=
    (jet_U.mul (Jet2.const ((-(2311/128))))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((U w) * (U w)) * (589471/43520))) (0) (0) (0) (589471/43520) ((-(589471/21760))) (589471/43520) :=
    (h1.mul (Jet2.const (589471/43520))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((U w) * ((-(2311/128)))) + (((U w) * (U w)) * (589471/43520)))) (0) (2311/128) ((-(2311/128))) ((-(2081713/130560))) ((-(2064221/65280))) (275507/130560) :=
    (h2.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((V w) * (V w))) (0) (0) (0) (1) (2) (1) :=
    (jet_V.mul jet_V).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Jet2 (fun w => (((V w) * (V w)) * (5190529/130560))) (0) (0) (0) (5190529/130560) (5190529/65280) (5190529/130560) :=
    (h5.mul (Jet2.const (5190529/130560))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Jet2 (fun w => ((((U w) * ((-(2311/128)))) + (((U w) * (U w)) * (589471/43520))) + (((V w) * (V w)) * (5190529/130560)))) (0) (2311/128) ((-(2311/128))) (64767/2720) (781577/16320) (455503/10880) :=
    (h4.add h6).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Jet2 (fun w => (((U w) * (U w)) * (U w))) (0) (0) (0) (0) (0) (0) :=
    (h1.mul jet_U).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Jet2 (fun w => ((((U w) * (U w)) * (U w)) * (72))) (0) (0) (0) (0) (0) (0) :=
    (h8.mul (Jet2.const (72))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Jet2 (fun w => (((((U w) * ((-(2311/128)))) + (((U w) * (U w)) * (589471/43520))) + (((V w) * (V w)) * (5190529/130560))) + ((((U w) * (U w)) * (U w)) * (72)))) (0) (2311/128) ((-(2311/128))) (64767/2720) (781577/16320) (455503/10880) :=
    (h7.add h9).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Jet2 (fun w => ((((((U w) * ((-(2311/128)))) + (((U w) * (U w)) * (589471/43520))) + (((V w) * (V w)) * (5190529/130560))) + ((((U w) * (U w)) * (U w)) * (72))) + (255/8))) (255/8) (2311/128) ((-(2311/128))) (64767/2720) (781577/16320) (455503/10880) :=
    (h10.add (Jet2.const (255/8))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h11.congr_fun fun w => ?_
  simp only [Gu]; try ring

lemma jet_Gv : Jet2 (fun w => Gv (U w) (V w)) (0) ((-(4489/128))) ((-(4489/128))) ((-(181399/8160))) (0) (1870291/32640) := by
  have h1 : Jet2 (fun w => ((V w) * ((-(4489/128))))) (0) ((-(4489/128))) ((-(4489/128))) (219961/3840) (0) ((-(85291/3840))) :=
    (jet_V.mul (Jet2.const ((-(4489/128))))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((U w) * (V w))) (0) (0) (0) ((-1)) (0) (1) :=
    (jet_U.mul jet_V).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((U w) * (V w)) * (5190529/65280))) (0) (0) (0) ((-(5190529/65280))) (0) (5190529/65280) :=
    (h2.mul (Jet2.const (5190529/65280))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((V w) * ((-(4489/128)))) + (((U w) * (V w)) * (5190529/65280)))) (0) ((-(4489/128))) ((-(4489/128))) ((-(181399/8160))) (0) (1870291/32640) :=
    (h1.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h4.congr_fun fun w => ?_
  simp only [Gv]; try ring

lemma jet_Guu : Jet2 (fun w => Guu (U w)) ((-(2311/128))) ((-(589471/21760))) (589471/21760) (169888879/652800) ((-(36864929/86700))) (152204749/652800) := by
  have h1 : Jet2 (fun w => ((U w) * (589471/21760))) (0) ((-(589471/21760))) (589471/21760) (28884079/652800) (589471/86700) (11199949/652800) :=
    (jet_U.mul (Jet2.const (589471/21760))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((U w) * (U w))) (0) (0) (0) (1) ((-2)) (1) :=
    (jet_U.mul jet_U).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((U w) * (U w)) * (216))) (0) (0) (0) (216) ((-432)) (216) :=
    (h2.mul (Jet2.const (216))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((U w) * (589471/21760)) + (((U w) * (U w)) * (216)))) (0) ((-(589471/21760))) (589471/21760) (169888879/652800) ((-(36864929/86700))) (152204749/652800) :=
    (h1.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((((U w) * (589471/21760)) + (((U w) * (U w)) * (216))) + ((-(2311/128))))) ((-(2311/128))) ((-(589471/21760))) (589471/21760) (169888879/652800) ((-(36864929/86700))) (152204749/652800) :=
    (h4.add (Jet2.const ((-(2311/128))))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h5.congr_fun fun w => ?_
  simp only [Guu]; try ring

lemma jet_Guv : Jet2 (fun w => Guv (V w)) (0) (5190529/65280) (5190529/65280) ((-(254335921/1958400))) (0) (98620051/1958400) := by
  have h1 : Jet2 (fun w => ((V w) * (5190529/65280))) (0) (5190529/65280) (5190529/65280) ((-(254335921/1958400))) (0) (98620051/1958400) :=
    (jet_V.mul (Jet2.const (5190529/65280))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [Guv]; try ring

lemma jet_Gvv : Jet2 (fun w => Gvv (U w)) ((-(4489/128))) ((-(5190529/65280))) (5190529/65280) (254335921/1958400) (5190529/260100) (98620051/1958400) := by
  have h1 : Jet2 (fun w => ((U w) * (5190529/65280))) (0) ((-(5190529/65280))) (5190529/65280) (254335921/1958400) (5190529/260100) (98620051/1958400) :=
    (jet_U.mul (Jet2.const (5190529/65280))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => (((U w) * (5190529/65280)) + ((-(4489/128))))) ((-(4489/128))) ((-(5190529/65280))) (5190529/65280) (254335921/1958400) (5190529/260100) (98620051/1958400) :=
    (h1.add (Jet2.const ((-(4489/128))))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h2.congr_fun fun w => ?_
  simp only [Gvv]; try ring

lemma jet_ca : Jet2 (fun w => 16 / 255 * Gu (U w) (V w) + 16 / 225 * Gv (U w) (V w)) (2) ((-(5206/3825))) ((-(55489/15300))) ((-(84634/975375))) (781577/260100) (26146291/3901500) := by
  have h1 : Jet2 (fun w => ((Gu (U w) (V w)) * (16/255))) (2) (2311/2040) ((-(2311/2040))) (21589/14450) (781577/260100) (455503/173400) :=
    (jet_Gu.mul (Jet2.const (16/255))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((Gv (U w) (V w)) * (16/225))) (0) ((-(4489/1800))) ((-(4489/1800))) ((-(181399/114750))) (0) (1870291/459000) :=
    (jet_Gv.mul (Jet2.const (16/225))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((Gu (U w) (V w)) * (16/255)) + ((Gv (U w) (V w)) * (16/225)))) (2) ((-(5206/3825))) ((-(55489/15300))) ((-(84634/975375))) (781577/260100) (26146291/3901500) :=
    (h1.add h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h3.congr_fun fun w => ?_
  ring

lemma jet_cb : Jet2 (fun w => 16 / 255 * Gu (U w) (V w) - 16 / 225 * Gv (U w) (V w)) (2) (55489/15300) (5206/3825) (2999149/975375) (781577/260100) ((-(1412164/975375))) := by
  have h1 : Jet2 (fun w => ((Gu (U w) (V w)) * (16/255))) (2) (2311/2040) ((-(2311/2040))) (21589/14450) (781577/260100) (455503/173400) :=
    (jet_Gu.mul (Jet2.const (16/255))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((Gv (U w) (V w)) * (16/225))) (0) ((-(4489/1800))) ((-(4489/1800))) ((-(181399/114750))) (0) (1870291/459000) :=
    (jet_Gv.mul (Jet2.const (16/225))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((-1)) * ((Gv (U w) (V w)) * (16/225)))) (0) (4489/1800) (4489/1800) (181399/114750) (0) ((-(1870291/459000))) :=
    ((Jet2.const ((-1))).mul h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((Gu (U w) (V w)) * (16/255)) + (((-1)) * ((Gv (U w) (V w)) * (16/225))))) (2) (55489/15300) (5206/3825) (2999149/975375) (781577/260100) ((-(1412164/975375))) :=
    (h1.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h4.congr_fun fun w => ?_
  ring

noncomputable def S12 (w : ℝ × ℝ) : ℝ := l1 w + l2 w

lemma jet_S12 : Jet2 (fun w => S12 w) (5/4) ((-(3/4))) ((-1)) (1) (1) (1) := by
  have h1 : Jet2 (fun w => ((l1 w) + (l2 w))) (5/4) ((-(3/4))) ((-1)) (1) (1) (1) :=
    (jet_l1.add jet_l2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [S12]; try ring

noncomputable def T12 (w : ℝ × ℝ) : ℝ := k1 w + k2 w

lemma jet_T12 : Jet2 (fun w => T12 w) (5) ((-3)) (1) (4) (1) (0) := by
  have h1 : Jet2 (fun w => ((k1 w) + (k2 w))) (5) ((-3)) (1) (4) (1) (0) :=
    (jet_k1.add jet_k2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [T12]; try ring

noncomputable def p12 (w : ℝ × ℝ) : ℝ := 2 * (l1 w ^ 2 - l2 w ^ 2)

lemma jet_p12 : Jet2 (fun w => p12 w) ((-(15/8))) (17/4) (4) ((-(47/8))) ((-8)) ((-6)) := by
  have h1 : Jet2 (fun w => ((l1 w) * (l1 w))) (1/16) (1/8) (0) (1/16) (0) (0) :=
    (jet_l1.mul jet_l1).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((l2 w) * (l2 w))) (1) ((-2)) ((-2)) (3) (4) (3) :=
    (jet_l2.mul jet_l2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((-1)) * ((l2 w) * (l2 w)))) ((-1)) (2) (2) ((-3)) ((-4)) ((-3)) :=
    ((Jet2.const ((-1))).mul h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((l1 w) * (l1 w)) + (((-1)) * ((l2 w) * (l2 w))))) ((-(15/16))) (17/8) (2) ((-(47/16))) ((-4)) ((-3)) :=
    (h1.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((((l1 w) * (l1 w)) + (((-1)) * ((l2 w) * (l2 w)))) * (2))) ((-(15/8))) (17/4) (4) ((-(47/8))) ((-8)) ((-6)) :=
    (h4.mul (Jet2.const (2))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h5.congr_fun fun w => ?_
  simp only [p12]; try ring

noncomputable def q12 (w : ℝ × ℝ) : ℝ := -2 * (k1 w ^ 2 - k2 w ^ 2)

lemma jet_q12 : Jet2 (fun w => q12 w) ((-30)) (68) (4) ((-94)) (8) (2) := by
  have h1 : Jet2 (fun w => ((k1 w) * (k1 w))) (16) ((-32)) (0) (48) (0) (0) :=
    (jet_k1.mul jet_k1).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((k2 w) * (k2 w))) (1) (2) (2) (1) (4) (1) :=
    (jet_k2.mul jet_k2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((-1)) * ((k2 w) * (k2 w)))) ((-1)) ((-2)) ((-2)) ((-1)) ((-4)) ((-1)) :=
    ((Jet2.const ((-1))).mul h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((k1 w) * (k1 w)) + (((-1)) * ((k2 w) * (k2 w))))) (15) ((-34)) ((-2)) (47) ((-4)) ((-1)) :=
    (h1.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((((k1 w) * (k1 w)) + (((-1)) * ((k2 w) * (k2 w)))) * ((-2)))) ((-30)) (68) (4) ((-94)) (8) (2) :=
    (h4.mul (Jet2.const ((-2)))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h5.congr_fun fun w => ?_
  simp only [q12]; try ring

noncomputable def S13 (w : ℝ × ℝ) : ℝ := l1 w + l3 w

lemma jet_S13 : Jet2 (fun w => S13 w) (17/4) (1/4) (4) (0) (0) (0) := by
  have h1 : Jet2 (fun w => ((l1 w) + (l3 w))) (17/4) (1/4) (4) (0) (0) (0) :=
    (jet_l1.add jet_l3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [S13]; try ring

noncomputable def T13 (w : ℝ × ℝ) : ℝ := k1 w + k3 w

lemma jet_T13 : Jet2 (fun w => T13 w) (17/4) ((-4)) ((-(1/4))) (4) (0) (1/4) := by
  have h1 : Jet2 (fun w => ((k1 w) + (k3 w))) (17/4) ((-4)) ((-(1/4))) (4) (0) (1/4) :=
    (jet_k1.add jet_k3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [T13]; try ring

noncomputable def p13 (w : ℝ × ℝ) : ℝ := 2 * (l1 w ^ 2 - l3 w ^ 2)

lemma jet_p13 : Jet2 (fun w => p13 w) ((-(255/8))) (1/4) ((-64)) (1/8) (0) ((-32)) := by
  have h1 : Jet2 (fun w => ((l1 w) * (l1 w))) (1/16) (1/8) (0) (1/16) (0) (0) :=
    (jet_l1.mul jet_l1).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((l3 w) * (l3 w))) (16) (0) (32) (0) (0) (16) :=
    (jet_l3.mul jet_l3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((-1)) * ((l3 w) * (l3 w)))) ((-16)) (0) ((-32)) (0) (0) ((-16)) :=
    ((Jet2.const ((-1))).mul h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((l1 w) * (l1 w)) + (((-1)) * ((l3 w) * (l3 w))))) ((-(255/16))) (1/8) ((-32)) (1/16) (0) ((-16)) :=
    (h1.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((((l1 w) * (l1 w)) + (((-1)) * ((l3 w) * (l3 w)))) * (2))) ((-(255/8))) (1/4) ((-64)) (1/8) (0) ((-32)) :=
    (h4.mul (Jet2.const (2))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h5.congr_fun fun w => ?_
  simp only [p13]; try ring

noncomputable def q13 (w : ℝ × ℝ) : ℝ := -2 * (k1 w ^ 2 - k3 w ^ 2)

lemma jet_q13 : Jet2 (fun w => q13 w) ((-(255/8))) (64) ((-(1/4))) ((-96)) (0) (3/8) := by
  have h1 : Jet2 (fun w => ((k1 w) * (k1 w))) (16) ((-32)) (0) (48) (0) (0) :=
    (jet_k1.mul jet_k1).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((k3 w) * (k3 w))) (1/16) (0) ((-(1/8))) (0) (0) (3/16) :=
    (jet_k3.mul jet_k3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((-1)) * ((k3 w) * (k3 w)))) ((-(1/16))) (0) (1/8) (0) (0) ((-(3/16))) :=
    ((Jet2.const ((-1))).mul h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((k1 w) * (k1 w)) + (((-1)) * ((k3 w) * (k3 w))))) (255/16) ((-32)) (1/8) (48) (0) ((-(3/16))) :=
    (h1.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((((k1 w) * (k1 w)) + (((-1)) * ((k3 w) * (k3 w)))) * ((-2)))) ((-(255/8))) (64) ((-(1/4))) ((-96)) (0) (3/8) :=
    (h4.mul (Jet2.const ((-2)))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h5.congr_fun fun w => ?_
  simp only [q13]; try ring

noncomputable def S23 (w : ℝ × ℝ) : ℝ := l2 w + l3 w

lemma jet_S23 : Jet2 (fun w => S23 w) (5) ((-1)) (3) (1) (1) (1) := by
  have h1 : Jet2 (fun w => ((l2 w) + (l3 w))) (5) ((-1)) (3) (1) (1) (1) :=
    (jet_l2.add jet_l3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [S23]; try ring

noncomputable def T23 (w : ℝ × ℝ) : ℝ := k2 w + k3 w

lemma jet_T23 : Jet2 (fun w => T23 w) (5/4) (1) (3/4) (0) (1) (1/4) := by
  have h1 : Jet2 (fun w => ((k2 w) + (k3 w))) (5/4) (1) (3/4) (0) (1) (1/4) :=
    (jet_k2.add jet_k3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun fun w => ?_
  simp only [T23]; try ring

noncomputable def p23 (w : ℝ × ℝ) : ℝ := 2 * (l2 w ^ 2 - l3 w ^ 2)

lemma jet_p23 : Jet2 (fun w => p23 w) ((-30)) ((-4)) ((-68)) (6) (8) ((-26)) := by
  have h1 : Jet2 (fun w => ((l2 w) * (l2 w))) (1) ((-2)) ((-2)) (3) (4) (3) :=
    (jet_l2.mul jet_l2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((l3 w) * (l3 w))) (16) (0) (32) (0) (0) (16) :=
    (jet_l3.mul jet_l3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((-1)) * ((l3 w) * (l3 w)))) ((-16)) (0) ((-32)) (0) (0) ((-16)) :=
    ((Jet2.const ((-1))).mul h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((l2 w) * (l2 w)) + (((-1)) * ((l3 w) * (l3 w))))) ((-15)) ((-2)) ((-34)) (3) (4) ((-13)) :=
    (h1.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((((l2 w) * (l2 w)) + (((-1)) * ((l3 w) * (l3 w)))) * (2))) ((-30)) ((-4)) ((-68)) (6) (8) ((-26)) :=
    (h4.mul (Jet2.const (2))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h5.congr_fun fun w => ?_
  simp only [p23]; try ring

noncomputable def q23 (w : ℝ × ℝ) : ℝ := -2 * (k2 w ^ 2 - k3 w ^ 2)

lemma jet_q23 : Jet2 (fun w => q23 w) ((-(15/8))) ((-4)) ((-(17/4))) ((-2)) ((-8)) ((-(13/8))) := by
  have h1 : Jet2 (fun w => ((k2 w) * (k2 w))) (1) (2) (2) (1) (4) (1) :=
    (jet_k2.mul jet_k2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => ((k3 w) * (k3 w))) (1/16) (0) ((-(1/8))) (0) (0) (3/16) :=
    (jet_k3.mul jet_k3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => (((-1)) * ((k3 w) * (k3 w)))) ((-(1/16))) (0) (1/8) (0) (0) ((-(3/16))) :=
    ((Jet2.const ((-1))).mul h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => (((k2 w) * (k2 w)) + (((-1)) * ((k3 w) * (k3 w))))) (15/16) (2) (17/8) (1) (4) (13/16) :=
    (h1.add h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => ((((k2 w) * (k2 w)) + (((-1)) * ((k3 w) * (k3 w)))) * ((-2)))) ((-(15/8))) ((-4)) ((-(17/4))) ((-2)) ((-8)) ((-(13/8))) :=
    (h4.mul (Jet2.const ((-2)))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h5.congr_fun fun w => ?_
  simp only [q23]; try ring

lemma jet_12_12 : Jet2 (fun w => Bil (U w) (V w) (S12 w) (T12 w) (p12 w) (q12 w) (S12 w) (T12 w) (p12 w) (q12 w)) (0) (0) (0) (63493/48) (3111099/462400) (636305173/2774400) := by
  have h1 : Jet2 (fun w => ((p12 w) + (q12 w))) ((-(255/8))) (289/4) (8) ((-(799/8))) (0) ((-4)) :=
    (jet_p12.add jet_q12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => (((-1)) * (q12 w))) (30) ((-68)) ((-4)) (94) ((-8)) ((-2)) :=
    ((Jet2.const ((-1))).mul jet_q12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => ((p12 w) + (((-1)) * (q12 w)))) (225/8) ((-(255/4))) (0) (705/8) ((-16)) ((-8)) :=
    (jet_p12.add h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => ((p12 w) + (q12 w))) ((-(255/8))) (289/4) (8) ((-(799/8))) (0) ((-4)) :=
    (jet_p12.add jet_q12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => (((p12 w) + (q12 w)) * (1))) ((-(255/8))) (289/4) (8) ((-(799/8))) (0) ((-4)) :=
    (h4.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Jet2 (fun w => (((-1)) * (q12 w))) (30) ((-68)) ((-4)) (94) ((-8)) ((-2)) :=
    ((Jet2.const ((-1))).mul jet_q12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Jet2 (fun w => ((p12 w) + (((-1)) * (q12 w)))) (225/8) ((-(255/4))) (0) (705/8) ((-16)) ((-8)) :=
    (jet_p12.add h6).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Jet2 (fun w => (((p12 w) + (((-1)) * (q12 w))) * (1))) (225/8) ((-(255/4))) (0) (705/8) ((-16)) ((-8)) :=
    (h7.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Jet2 (fun w => ((S12 w) * (S12 w))) (25/16) ((-(15/8))) ((-(5/2))) (49/16) (4) (7/2) :=
    (jet_S12.mul jet_S12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Jet2 (fun w => ((T12 w) * (T12 w))) (25) ((-30)) (10) (49) (4) (1) :=
    (jet_T12.mul jet_T12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Jet2 (fun w => (((S12 w) * (S12 w)) + ((T12 w) * (T12 w)))) (425/16) ((-(255/8))) (15/2) (833/16) (8) (9/2) :=
    (h9.add h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Jet2 (fun w => ((((S12 w) * (S12 w)) + ((T12 w) * (T12 w))) * (16/255))) (5/3) ((-2)) (8/17) (49/15) (128/255) (24/85) :=
    (h11.mul (Jet2.const (16/255))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : Jet2 (fun w => ((Gu (U w) (V w)) * ((((S12 w) * (S12 w)) + ((T12 w) * (T12 w))) * (16/255)))) (425/8) ((-(12925/384))) ((-(5795/384))) (117179/1088) (20221/144) (458791/6528) :=
    (jet_Gu.mul h12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Jet2 (fun w => (((-1)) * ((T12 w) * (T12 w)))) ((-25)) (30) ((-10)) ((-49)) ((-4)) ((-1)) :=
    ((Jet2.const ((-1))).mul h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : Jet2 (fun w => (((S12 w) * (S12 w)) + (((-1)) * ((T12 w) * (T12 w))))) ((-(375/16))) (225/8) ((-(25/2))) ((-(735/16))) (0) (5/2) :=
    (h9.add h14).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Jet2 (fun w => ((((S12 w) * (S12 w)) + (((-1)) * ((T12 w) * (T12 w)))) * (16/225))) ((-(5/3))) (2) ((-(8/9))) ((-(49/15))) (0) (8/45) :=
    (h15.mul (Jet2.const (16/225))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : Jet2 (fun w => ((Gv (U w) (V w)) * ((((S12 w) * (S12 w)) + (((-1)) * ((T12 w) * (T12 w)))) * (16/225)))) (0) (22445/384) (22445/384) ((-(324019/9792))) ((-(22445/576))) ((-(419929/6528))) :=
    (jet_Gv.mul h16).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : Jet2 (fun w => (((Gu (U w) (V w)) * ((((S12 w) * (S12 w)) + ((T12 w) * (T12 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S12 w)) + (((-1)) * ((T12 w) * (T12 w)))) * (16/225))))) (425/8) (595/24) (2775/64) (1343/18) (58439/576) (381/64) :=
    (h13.add h17).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : Jet2 (fun w => ((Guu (U w)) * (64/65025))) ((-(2311/130050))) ((-(589471/22108500))) (589471/22108500) (169888879/663255000) ((-(589838864/1409416875))) (152204749/663255000) :=
    (jet_Guu.mul (Jet2.const (64/65025))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : Jet2 (fun w => (((p12 w) + (q12 w)) * (((p12 w) + (q12 w)) * (1)))) (65025/64) ((-(73695/16))) ((-510)) (370787/32) (1156) (319) :=
    (h1.mul h5).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : Jet2 (fun w => (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p12 w) + (q12 w)) * (1))))) ((-(2311/128))) (3574619/65280) (2360029/65280) (346929037/1958400) ((-(461897449/832320))) (7121002967/33292800) :=
    (h19.mul h20).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 : Jet2 (fun w => ((((Gu (U w) (V w)) * ((((S12 w) * (S12 w)) + ((T12 w) * (T12 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S12 w)) + (((-1)) * ((T12 w) * (T12 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p12 w) + (q12 w)) * (1)))))) (4489/128) (5193019/65280) (5190529/65280) (493047437/1958400) ((-(62908849/138720))) (7319199167/33292800) :=
    (h18.add h21).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : Jet2 (fun w => ((Guv (V w)) * (64/57375))) (0) (5190529/58522500) (5190529/58522500) ((-(254335921/1755675000))) (0) (98620051/1755675000) :=
    (jet_Guv.mul (Jet2.const (64/57375))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : Jet2 (fun w => (((p12 w) + (q12 w)) * (((p12 w) + (((-1)) * (q12 w))) * (1)))) ((-(57375/64))) (65025/16) (225) ((-(327165/32))) (0) (285/2) :=
    (h1.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : Jet2 (fun w => ((((p12 w) + (q12 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w))))) ((-(57375/64))) (65025/16) (225) ((-(327165/32))) (0) (285/2) :=
    (h5.mul h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 : Jet2 (fun w => ((((p12 w) + (q12 w)) * (((p12 w) + (((-1)) * (q12 w))) * (1))) + ((((p12 w) + (q12 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w)))))) ((-(57375/32))) (65025/8) (450) ((-(327165/16))) (0) (285) :=
    (h24.add h25).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h27 : Jet2 (fun w => (((Guv (V w)) * (64/57375)) * ((((p12 w) + (q12 w)) * (((p12 w) + (((-1)) * (q12 w))) * (1))) + ((((p12 w) + (q12 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w))))))) (0) ((-(5190529/32640))) ((-(5190529/32640))) (192049573/195840) (316622269/416160) ((-(67476877/1109760))) :=
    (h23.mul h26).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 : Jet2 (fun w => (((((Gu (U w) (V w)) * ((((S12 w) * (S12 w)) + ((T12 w) * (T12 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S12 w)) + (((-1)) * ((T12 w) * (T12 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p12 w) + (q12 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p12 w) + (q12 w)) * (((p12 w) + (((-1)) * (q12 w))) * (1))) + ((((p12 w) + (q12 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w)))))))) (4489/128) ((-(5188039/65280))) ((-(5190529/65280))) (268171463/217600) (63947861/208080) (5294892857/33292800) :=
    (h22.add h27).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h29 : Jet2 (fun w => ((Gvv (U w)) * (64/50625))) ((-(4489/101250))) ((-(5190529/51637500))) (5190529/51637500) (254335921/1549125000) (83048464/3291890625) (98620051/1549125000) :=
    (jet_Gvv.mul (Jet2.const (64/50625))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 : Jet2 (fun w => (((p12 w) + (((-1)) * (q12 w))) * (((p12 w) + (((-1)) * (q12 w))) * (1)))) (50625/64) ((-(57375/16))) (0) (288675/32) ((-900)) ((-450)) :=
    (h3.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 : Jet2 (fun w => (((Gvv (U w)) * (64/50625)) * (((p12 w) + (((-1)) * (q12 w))) * (((p12 w) + (((-1)) * (q12 w))) * (1))))) ((-(4489/128))) (5188039/65280) (5190529/65280) (58990411/652800) ((-(1250957329/4161600))) (137692307/1958400) :=
    (h29.mul h30).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 : Jet2 (fun w => ((((((Gu (U w) (V w)) * ((((S12 w) * (S12 w)) + ((T12 w) * (T12 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S12 w)) + (((-1)) * ((T12 w) * (T12 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p12 w) + (q12 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p12 w) + (q12 w)) * (((p12 w) + (((-1)) * (q12 w))) * (1))) + ((((p12 w) + (q12 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w))))))) + (((Gvv (U w)) * (64/50625)) * (((p12 w) + (((-1)) * (q12 w))) * (((p12 w) + (((-1)) * (q12 w))) * (1)))))) (0) (0) (0) (63493/48) (3111099/462400) (636305173/2774400) :=
    (h28.add h31).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h32.congr_fun fun w => ?_
  simp only [Bil]; try ring

lemma jet_13_13 : Jet2 (fun w => Bil (U w) (V w) (S13 w) (T13 w) (p13 w) (q13 w) (S13 w) (T13 w) (p13 w) (q13 w)) (1/32) (39129/2720) ((-(39129/2720))) (1421828041/924800) ((-(124971707/138720))) (1435131901/924800) := by
  have h1 : Jet2 (fun w => ((p13 w) + (q13 w))) ((-(255/4))) (257/4) ((-(257/4))) ((-(767/8))) (0) ((-(253/8))) :=
    (jet_p13.add jet_q13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => (((-1)) * (q13 w))) (255/8) ((-64)) (1/4) (96) (0) ((-(3/8))) :=
    ((Jet2.const ((-1))).mul jet_q13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => ((p13 w) + (((-1)) * (q13 w)))) (0) ((-(255/4))) ((-(255/4))) (769/8) (0) ((-(259/8))) :=
    (jet_p13.add h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => ((p13 w) + (q13 w))) ((-(255/4))) (257/4) ((-(257/4))) ((-(767/8))) (0) ((-(253/8))) :=
    (jet_p13.add jet_q13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => (((p13 w) + (q13 w)) * (1))) ((-(255/4))) (257/4) ((-(257/4))) ((-(767/8))) (0) ((-(253/8))) :=
    (h4.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Jet2 (fun w => (((-1)) * (q13 w))) (255/8) ((-64)) (1/4) (96) (0) ((-(3/8))) :=
    ((Jet2.const ((-1))).mul jet_q13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Jet2 (fun w => ((p13 w) + (((-1)) * (q13 w)))) (0) ((-(255/4))) ((-(255/4))) (769/8) (0) ((-(259/8))) :=
    (jet_p13.add h6).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Jet2 (fun w => (((p13 w) + (((-1)) * (q13 w))) * (1))) (0) ((-(255/4))) ((-(255/4))) (769/8) (0) ((-(259/8))) :=
    (h7.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Jet2 (fun w => ((S13 w) * (S13 w))) (289/16) (17/8) (34) (1/16) (2) (16) :=
    (jet_S13.mul jet_S13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Jet2 (fun w => ((T13 w) * (T13 w))) (289/16) ((-34)) ((-(17/8))) (50) (2) (35/16) :=
    (jet_T13.mul jet_T13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Jet2 (fun w => (((S13 w) * (S13 w)) + ((T13 w) * (T13 w)))) (289/8) ((-(255/8))) (255/8) (801/16) (4) (291/16) :=
    (h9.add h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Jet2 (fun w => ((((S13 w) * (S13 w)) + ((T13 w) * (T13 w))) * (16/255))) (34/15) ((-2)) (2) (267/85) (64/255) (97/85) :=
    (h11.mul (Jet2.const (16/255))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : Jet2 (fun w => ((Gu (U w) (V w)) * ((((S13 w) * (S13 w)) + ((T13 w) * (T13 w))) * (16/255)))) (289/4) ((-(21913/960))) (21913/960) (188781/1600) (84947/450) (228389/2400) :=
    (jet_Gu.mul h12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Jet2 (fun w => (((-1)) * ((T13 w) * (T13 w)))) ((-(289/16))) (34) (17/8) ((-50)) ((-2)) ((-(35/16))) :=
    ((Jet2.const ((-1))).mul h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : Jet2 (fun w => (((S13 w) * (S13 w)) + (((-1)) * ((T13 w) * (T13 w))))) (0) (289/8) (289/8) ((-(799/16))) (0) (221/16) :=
    (h9.add h14).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Jet2 (fun w => ((((S13 w) * (S13 w)) + (((-1)) * ((T13 w) * (T13 w)))) * (16/225))) (0) (578/225) (578/225) ((-(799/225))) (0) (221/225) :=
    (h15.mul (Jet2.const (16/225))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : Jet2 (fun w => ((Gv (U w) (V w)) * ((((S13 w) * (S13 w)) + (((-1)) * ((T13 w) * (T13 w)))) * (16/225)))) (0) (0) (0) ((-(1297321/14400))) ((-(1297321/7200))) ((-(1297321/14400))) :=
    (jet_Gv.mul h16).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : Jet2 (fun w => (((Gu (U w) (V w)) * ((((S13 w) * (S13 w)) + ((T13 w) * (T13 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S13 w) * (S13 w)) + (((-1)) * ((T13 w) * (T13 w)))) * (16/225))))) (289/4) ((-(21913/960))) (21913/960) (100427/3600) (61831/7200) (73013/14400) :=
    (h13.add h17).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : Jet2 (fun w => ((Guu (U w)) * (64/65025))) ((-(2311/130050))) ((-(589471/22108500))) (589471/22108500) (169888879/663255000) ((-(589838864/1409416875))) (152204749/663255000) :=
    (jet_Guu.mul (Jet2.const (64/65025))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : Jet2 (fun w => (((p13 w) + (q13 w)) * (((p13 w) + (q13 w)) * (1)))) (65025/16) ((-(65535/8))) (65535/8) (130817/8) ((-(66049/8))) (32641/4) :=
    (h1.mul h5).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : Jet2 (fun w => (((Guu (U w)) * (64/65025)) * (((p13 w) + (q13 w)) * (((p13 w) + (q13 w)) * (1))))) ((-(2311/32))) (121459/3264) ((-(121459/3264))) (8063716697/8323200) ((-(1035679747/520200))) (8373437147/8323200) :=
    (h19.mul h20).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 : Jet2 (fun w => ((((Gu (U w) (V w)) * ((((S13 w) * (S13 w)) + ((T13 w) * (T13 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S13 w) * (S13 w)) + (((-1)) * ((T13 w) * (T13 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p13 w) + (q13 w)) * (((p13 w) + (q13 w)) * (1)))))) (1/32) (39129/2720) ((-(39129/2720))) (2765301307/2774400) ((-(1374949943/693600))) (2805212887/2774400) :=
    (h18.add h21).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : Jet2 (fun w => ((Guv (V w)) * (64/57375))) (0) (5190529/58522500) (5190529/58522500) ((-(254335921/1755675000))) (0) (98620051/1755675000) :=
    (jet_Guv.mul (Jet2.const (64/57375))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : Jet2 (fun w => (((p13 w) + (q13 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1)))) (0) (65025/16) (65025/16) ((-(327165/32))) (0) (197115/32) :=
    (h1.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : Jet2 (fun w => ((((p13 w) + (q13 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w))))) (0) (65025/16) (65025/16) ((-(327165/32))) (0) (197115/32) :=
    (h5.mul h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 : Jet2 (fun w => ((((p13 w) + (q13 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1))) + ((((p13 w) + (q13 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w)))))) (0) (65025/8) (65025/8) ((-(327165/16))) (0) (197115/16) :=
    (h24.add h25).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h27 : Jet2 (fun w => (((Guv (V w)) * (64/57375)) * ((((p13 w) + (q13 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1))) + ((((p13 w) + (q13 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w))))))) (0) (0) (0) (5190529/7200) (5190529/3600) (5190529/7200) :=
    (h23.mul h26).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 : Jet2 (fun w => (((((Gu (U w) (V w)) * ((((S13 w) * (S13 w)) + ((T13 w) * (T13 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S13 w) * (S13 w)) + (((-1)) * ((T13 w) * (T13 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p13 w) + (q13 w)) * (((p13 w) + (q13 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p13 w) + (q13 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1))) + ((((p13 w) + (q13 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w)))))))) (1/32) (39129/2720) ((-(39129/2720))) (2859231089/1664640) ((-(1124724067/2080800))) (2883178037/1664640) :=
    (h22.add h27).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h29 : Jet2 (fun w => ((Gvv (U w)) * (64/50625))) ((-(4489/101250))) ((-(5190529/51637500))) (5190529/51637500) (254335921/1549125000) (83048464/3291890625) (98620051/1549125000) :=
    (jet_Gvv.mul (Jet2.const (64/50625))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 : Jet2 (fun w => (((p13 w) + (((-1)) * (q13 w))) * (((p13 w) + (((-1)) * (q13 w))) * (1)))) (0) (0) (0) (65025/16) (65025/8) (65025/16) :=
    (h3.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 : Jet2 (fun w => (((Gvv (U w)) * (64/50625)) * (((p13 w) + (((-1)) * (q13 w))) * (((p13 w) + (((-1)) * (q13 w))) * (1))))) (0) (0) (0) ((-(1297321/7200))) ((-(1297321/3600))) ((-(1297321/7200))) :=
    (h29.mul h30).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 : Jet2 (fun w => ((((((Gu (U w) (V w)) * ((((S13 w) * (S13 w)) + ((T13 w) * (T13 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S13 w) * (S13 w)) + (((-1)) * ((T13 w) * (T13 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p13 w) + (q13 w)) * (((p13 w) + (q13 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p13 w) + (q13 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1))) + ((((p13 w) + (q13 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w))))))) + (((Gvv (U w)) * (64/50625)) * (((p13 w) + (((-1)) * (q13 w))) * (((p13 w) + (((-1)) * (q13 w))) * (1)))))) (1/32) (39129/2720) ((-(39129/2720))) (1421828041/924800) ((-(124971707/138720))) (1435131901/924800) :=
    (h28.add h31).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h32.congr_fun fun w => ?_
  simp only [Bil]; try ring

lemma jet_23_23 : Jet2 (fun w => Bil (U w) (V w) (S23 w) (T23 w) (p23 w) (q23 w) (S23 w) (T23 w) (p23 w) (q23 w)) (0) (0) (0) (636305173/2774400) (3111099/462400) (63493/48) := by
  have h1 : Jet2 (fun w => ((p23 w) + (q23 w))) ((-(255/8))) ((-8)) ((-(289/4))) (4) (0) ((-(221/8))) :=
    (jet_p23.add jet_q23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => (((-1)) * (q23 w))) (15/8) (4) (17/4) (2) (8) (13/8) :=
    ((Jet2.const ((-1))).mul jet_q23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => ((p23 w) + (((-1)) * (q23 w)))) ((-(225/8))) (0) ((-(255/4))) (8) (16) ((-(195/8))) :=
    (jet_p23.add h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => ((p23 w) + (q23 w))) ((-(255/8))) ((-8)) ((-(289/4))) (4) (0) ((-(221/8))) :=
    (jet_p23.add jet_q23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => (((p23 w) + (q23 w)) * (1))) ((-(255/8))) ((-8)) ((-(289/4))) (4) (0) ((-(221/8))) :=
    (h4.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Jet2 (fun w => (((-1)) * (q23 w))) (15/8) (4) (17/4) (2) (8) (13/8) :=
    ((Jet2.const ((-1))).mul jet_q23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Jet2 (fun w => ((p23 w) + (((-1)) * (q23 w)))) ((-(225/8))) (0) ((-(255/4))) (8) (16) ((-(195/8))) :=
    (jet_p23.add h6).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Jet2 (fun w => (((p23 w) + (((-1)) * (q23 w))) * (1))) ((-(225/8))) (0) ((-(255/4))) (8) (16) ((-(195/8))) :=
    (h7.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Jet2 (fun w => ((S23 w) * (S23 w))) (25) ((-10)) (30) (11) (4) (19) :=
    (jet_S23.mul jet_S23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Jet2 (fun w => ((T23 w) * (T23 w))) (25/16) (5/2) (15/8) (1) (4) (19/16) :=
    (jet_T23.mul jet_T23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Jet2 (fun w => (((S23 w) * (S23 w)) + ((T23 w) * (T23 w)))) (425/16) ((-(15/2))) (255/8) (12) (8) (323/16) :=
    (h9.add h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Jet2 (fun w => ((((S23 w) * (S23 w)) + ((T23 w) * (T23 w))) * (16/255))) (5/3) ((-(8/17))) (2) (64/85) (128/255) (19/15) :=
    (h11.mul (Jet2.const (16/255))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : Jet2 (fun w => ((Gu (U w) (V w)) * ((((S23 w) * (S23 w)) + ((T23 w) * (T23 w))) * (16/255)))) (425/8) (5795/384) (12925/384) (30023/544) (20221/144) (483349/6528) :=
    (jet_Gu.mul h12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Jet2 (fun w => (((-1)) * ((T23 w) * (T23 w)))) ((-(25/16))) ((-(5/2))) ((-(15/8))) ((-1)) ((-4)) ((-(19/16))) :=
    ((Jet2.const ((-1))).mul h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : Jet2 (fun w => (((S23 w) * (S23 w)) + (((-1)) * ((T23 w) * (T23 w))))) (375/16) ((-(25/2))) (225/8) (10) (0) (285/16) :=
    (h9.add h14).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Jet2 (fun w => ((((S23 w) * (S23 w)) + (((-1)) * ((T23 w) * (T23 w)))) * (16/225))) (5/3) ((-(8/9))) (2) (32/45) (0) (19/15) :=
    (h15.mul (Jet2.const (16/225))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : Jet2 (fun w => ((Gv (U w) (V w)) * ((((S23 w) * (S23 w)) + (((-1)) * ((T23 w) * (T23 w)))) * (16/225)))) (0) ((-(22445/384))) ((-(22445/384))) ((-(3197/544))) ((-(22445/576))) (496657/19584) :=
    (jet_Gv.mul h16).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : Jet2 (fun w => (((Gu (U w) (V w)) * ((((S23 w) * (S23 w)) + ((T23 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S23 w) * (S23 w)) + (((-1)) * ((T23 w) * (T23 w)))) * (16/225))))) (425/8) ((-(2775/64))) ((-(595/24))) (789/16) (58439/576) (7157/72) :=
    (h13.add h17).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : Jet2 (fun w => ((Guu (U w)) * (64/65025))) ((-(2311/130050))) ((-(589471/22108500))) (589471/22108500) (169888879/663255000) ((-(589838864/1409416875))) (152204749/663255000) :=
    (jet_Guu.mul (Jet2.const (64/65025))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : Jet2 (fun w => (((p23 w) + (q23 w)) * (((p23 w) + (q23 w)) * (1)))) (65025/64) (510) (73695/16) ((-191)) (1156) (223397/32) :=
    (h1.mul h5).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : Jet2 (fun w => (((Guu (U w)) * (64/65025)) * (((p23 w) + (q23 w)) * (((p23 w) + (q23 w)) * (1))))) ((-(2311/128))) ((-(2360029/65280))) ((-(3574619/65280))) (8324617757/33292800) ((-(461897449/832320))) (454167607/1958400) :=
    (h19.mul h20).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 : Jet2 (fun w => ((((Gu (U w) (V w)) * ((((S23 w) * (S23 w)) + ((T23 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S23 w) * (S23 w)) + (((-1)) * ((T23 w) * (T23 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p23 w) + (q23 w)) * (((p23 w) + (q23 w)) * (1)))))) (4489/128) ((-(5190529/65280))) ((-(5193019/65280))) (9966368957/33292800) ((-(62908849/138720))) (648838007/1958400) :=
    (h18.add h21).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : Jet2 (fun w => ((Guv (V w)) * (64/57375))) (0) (5190529/58522500) (5190529/58522500) ((-(254335921/1755675000))) (0) (98620051/1755675000) :=
    (jet_Guv.mul (Jet2.const (64/57375))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : Jet2 (fun w => (((p23 w) + (q23 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1)))) (57375/64) (225) (65025/16) ((-(735/2))) (0) (197115/32) :=
    (h1.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : Jet2 (fun w => ((((p23 w) + (q23 w)) * (1)) * ((p23 w) + (((-1)) * (q23 w))))) (57375/64) (225) (65025/16) ((-(735/2))) (0) (197115/32) :=
    (h5.mul h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 : Jet2 (fun w => ((((p23 w) + (q23 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1))) + ((((p23 w) + (q23 w)) * (1)) * ((p23 w) + (((-1)) * (q23 w)))))) (57375/32) (450) (65025/8) ((-735)) (0) (197115/16) :=
    (h24.add h25).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h27 : Jet2 (fun w => (((Guv (V w)) * (64/57375)) * ((((p23 w) + (q23 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1))) + ((((p23 w) + (q23 w)) * (1)) * ((p23 w) + (((-1)) * (q23 w))))))) (0) (5190529/32640) (5190529/32640) ((-(243954863/1109760))) (316622269/416160) (160906399/195840) :=
    (h23.mul h26).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 : Jet2 (fun w => (((((Gu (U w) (V w)) * ((((S23 w) * (S23 w)) + ((T23 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S23 w) * (S23 w)) + (((-1)) * ((T23 w) * (T23 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p23 w) + (q23 w)) * (((p23 w) + (q23 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p23 w) + (q23 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1))) + ((((p23 w) + (q23 w)) * (1)) * ((p23 w) + (((-1)) * (q23 w)))))))) (4489/128) (5190529/65280) (5188039/65280) (2647723067/33292800) (63947861/208080) (752633999/652800) :=
    (h22.add h27).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h29 : Jet2 (fun w => ((Gvv (U w)) * (64/50625))) ((-(4489/101250))) ((-(5190529/51637500))) (5190529/51637500) (254335921/1549125000) (83048464/3291890625) (98620051/1549125000) :=
    (jet_Gvv.mul (Jet2.const (64/50625))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 : Jet2 (fun w => (((p23 w) + (((-1)) * (q23 w))) * (((p23 w) + (((-1)) * (q23 w))) * (1)))) (50625/64) (0) (57375/16) ((-450)) ((-900)) (173925/32) :=
    (h3.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 : Jet2 (fun w => (((Gvv (U w)) * (64/50625)) * (((p23 w) + (((-1)) * (q23 w))) * (((p23 w) + (((-1)) * (q23 w))) * (1))))) ((-(4489/128))) ((-(5190529/65280))) ((-(5188039/65280))) (293408177/1958400) ((-(1250957329/4161600))) (110870801/652800) :=
    (h29.mul h30).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 : Jet2 (fun w => ((((((Gu (U w) (V w)) * ((((S23 w) * (S23 w)) + ((T23 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S23 w) * (S23 w)) + (((-1)) * ((T23 w) * (T23 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p23 w) + (q23 w)) * (((p23 w) + (q23 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p23 w) + (q23 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1))) + ((((p23 w) + (q23 w)) * (1)) * ((p23 w) + (((-1)) * (q23 w))))))) + (((Gvv (U w)) * (64/50625)) * (((p23 w) + (((-1)) * (q23 w))) * (((p23 w) + (((-1)) * (q23 w))) * (1)))))) (0) (0) (0) (636305173/2774400) (3111099/462400) (63493/48) :=
    (h28.add h31).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h32.congr_fun fun w => ?_
  simp only [Bil]; try ring

lemma jet_12_13 : Jet2 (fun w => Bil (U w) (V w) (S12 w) (T12 w) (p12 w) (q12 w) (S13 w) (T13 w) (p13 w) (q13 w)) (1089/64) ((-(91839/5440))) ((-(579787/16320))) (3731506823/2774400) ((-(328941001/832320))) (1173956507/4161600) := by
  have h1 : Jet2 (fun w => ((p12 w) + (q12 w))) ((-(255/8))) (289/4) (8) ((-(799/8))) (0) ((-4)) :=
    (jet_p12.add jet_q12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => (((-1)) * (q12 w))) (30) ((-68)) ((-4)) (94) ((-8)) ((-2)) :=
    ((Jet2.const ((-1))).mul jet_q12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => ((p12 w) + (((-1)) * (q12 w)))) (225/8) ((-(255/4))) (0) (705/8) ((-16)) ((-8)) :=
    (jet_p12.add h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => ((p13 w) + (q13 w))) ((-(255/4))) (257/4) ((-(257/4))) ((-(767/8))) (0) ((-(253/8))) :=
    (jet_p13.add jet_q13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => (((p13 w) + (q13 w)) * (1))) ((-(255/4))) (257/4) ((-(257/4))) ((-(767/8))) (0) ((-(253/8))) :=
    (h4.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Jet2 (fun w => (((-1)) * (q13 w))) (255/8) ((-64)) (1/4) (96) (0) ((-(3/8))) :=
    ((Jet2.const ((-1))).mul jet_q13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Jet2 (fun w => ((p13 w) + (((-1)) * (q13 w)))) (0) ((-(255/4))) ((-(255/4))) (769/8) (0) ((-(259/8))) :=
    (jet_p13.add h6).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Jet2 (fun w => (((p13 w) + (((-1)) * (q13 w))) * (1))) (0) ((-(255/4))) ((-(255/4))) (769/8) (0) ((-(259/8))) :=
    (h7.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Jet2 (fun w => ((S12 w) * (S13 w))) (85/16) ((-(23/8))) (3/4) (65/16) (1) (1/4) :=
    (jet_S12.mul jet_S13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Jet2 (fun w => ((T12 w) * (T13 w))) (85/4) ((-(131/4))) (3) (49) (1) (1) :=
    (jet_T12.mul jet_T13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Jet2 (fun w => (((S12 w) * (S13 w)) + ((T12 w) * (T13 w)))) (425/16) ((-(285/8))) (15/4) (849/16) (2) (5/4) :=
    (h9.add h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Jet2 (fun w => ((((S12 w) * (S13 w)) + ((T12 w) * (T13 w))) * (16/255))) (5/3) ((-(38/17))) (4/17) (283/85) (32/255) (4/51) :=
    (h11.mul (Jet2.const (16/255))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : Jet2 (fun w => ((Gu (U w) (V w)) * ((((S12 w) * (S13 w)) + ((T12 w) * (T13 w))) * (16/255)))) (425/8) ((-(15805/384))) ((-(8675/384))) (6749/64) (18493/144) (26123/384) :=
    (jet_Gu.mul h12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Jet2 (fun w => (((-1)) * ((T12 w) * (T13 w)))) ((-(85/4))) (131/4) ((-3)) ((-49)) ((-1)) ((-1)) :=
    ((Jet2.const ((-1))).mul h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : Jet2 (fun w => (((S12 w) * (S13 w)) + (((-1)) * ((T12 w) * (T13 w))))) ((-(255/16))) (239/8) ((-(9/4))) ((-(719/16))) (0) ((-(3/4))) :=
    (h9.add h14).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Jet2 (fun w => ((((S12 w) * (S13 w)) + (((-1)) * ((T12 w) * (T13 w)))) * (16/225))) ((-(17/15))) (478/225) ((-(4/25))) ((-(719/225))) (0) ((-(4/75))) :=
    (h15.mul (Jet2.const (16/225))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : Jet2 (fun w => ((Gv (U w) (V w)) * ((((S12 w) * (S13 w)) + (((-1)) * ((T12 w) * (T13 w)))) * (16/225)))) (0) (76313/1920) (76313/1920) ((-(78897/1600))) ((-(992069/14400))) ((-(1708687/28800))) :=
    (jet_Gv.mul h16).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : Jet2 (fun w => (((Gu (U w) (V w)) * ((((S12 w) * (S13 w)) + ((T12 w) * (T13 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S13 w)) + (((-1)) * ((T12 w) * (T13 w)))) * (16/225))))) (425/8) ((-(113/80))) (16469/960) (22457/400) (857231/14400) (125269/14400) :=
    (h13.add h17).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : Jet2 (fun w => ((Guu (U w)) * (64/65025))) ((-(2311/130050))) ((-(589471/22108500))) (589471/22108500) (169888879/663255000) ((-(589838864/1409416875))) (152204749/663255000) :=
    (jet_Guu.mul (Jet2.const (64/65025))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : Jet2 (fun w => (((p12 w) + (q12 w)) * (((p13 w) + (q13 w)) * (1)))) (65025/32) ((-(212925/32))) (49215/32) (900167/64) ((-(66049/16))) (47939/64) :=
    (h1.mul h5).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : Jet2 (fun w => (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p13 w) + (q13 w)) * (1))))) ((-(2311/64))) (2090957/32640) (51551/1920) (1491402133/3329280) ((-(1035679747/1040400))) (8223475559/16646400) :=
    (h19.mul h20).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 : Jet2 (fun w => ((((Gu (U w) (V w)) * ((((S12 w) * (S13 w)) + ((T12 w) * (T13 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S13 w)) + (((-1)) * ((T12 w) * (T13 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p13 w) + (q13 w)) * (1)))))) (1089/64) (2044853/32640) (28163/640) (8391581177/16646400) ((-(3894979229/4161600))) (2789428841/5548800) :=
    (h18.add h21).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : Jet2 (fun w => ((Guv (V w)) * (64/57375))) (0) (5190529/58522500) (5190529/58522500) ((-(254335921/1755675000))) (0) (98620051/1755675000) :=
    (jet_Guv.mul (Jet2.const (64/57375))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : Jet2 (fun w => (((p12 w) + (q12 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1)))) (0) (65025/32) (65025/32) ((-(490875/64))) ((-(81855/16))) (33405/64) :=
    (h1.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : Jet2 (fun w => ((((p13 w) + (q13 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w))))) ((-(57375/32))) (187875/32) ((-(57825/32))) ((-(794265/64))) (81855/16) ((-(24285/64))) :=
    (h5.mul h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 : Jet2 (fun w => ((((p12 w) + (q12 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1))) + ((((p13 w) + (q13 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w)))))) ((-(57375/32))) (63225/8) (225) ((-(321285/16))) (0) (285/2) :=
    (h24.add h25).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h27 : Jet2 (fun w => (((Guv (V w)) * (64/57375)) * ((((p12 w) + (q12 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1))) + ((((p13 w) + (q13 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w))))))) (0) ((-(5190529/32640))) ((-(5190529/32640))) (5330673283/5548800) (5190529/7200) ((-(1344347011/16646400))) :=
    (h23.mul h26).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 : Jet2 (fun w => (((((Gu (U w) (V w)) * ((((S12 w) * (S13 w)) + ((T12 w) * (T13 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S13 w)) + (((-1)) * ((T12 w) * (T13 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p13 w) + (q13 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p12 w) + (q12 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1))) + ((((p13 w) + (q13 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w)))))))) (1089/64) ((-(786419/8160))) ((-(469277/4080))) (12191800513/8323200) ((-(99428163/462400))) (877992439/2080800) :=
    (h22.add h27).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h29 : Jet2 (fun w => ((Gvv (U w)) * (64/50625))) ((-(4489/101250))) ((-(5190529/51637500))) (5190529/51637500) (254335921/1549125000) (83048464/3291890625) (98620051/1549125000) :=
    (jet_Gvv.mul (Jet2.const (64/50625))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 : Jet2 (fun w => (((p12 w) + (((-1)) * (q12 w))) * (((p13 w) + (((-1)) * (q13 w))) * (1)))) (0) ((-(57375/32))) ((-(57375/32))) (433125/64) (65025/16) ((-(58275/64))) :=
    (h3.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 : Jet2 (fun w => (((Gvv (U w)) * (64/50625)) * (((p12 w) + (((-1)) * (q12 w))) * (((p13 w) + (((-1)) * (q13 w))) * (1))))) (0) (76313/960) (76313/960) ((-(862699/7200))) ((-(1297321/7200))) ((-(223771/1600))) :=
    (h29.mul h30).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 : Jet2 (fun w => ((((((Gu (U w) (V w)) * ((((S12 w) * (S13 w)) + ((T12 w) * (T13 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S13 w)) + (((-1)) * ((T12 w) * (T13 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p13 w) + (q13 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p12 w) + (q12 w)) * (((p13 w) + (((-1)) * (q13 w))) * (1))) + ((((p13 w) + (q13 w)) * (1)) * ((p12 w) + (((-1)) * (q12 w))))))) + (((Gvv (U w)) * (64/50625)) * (((p12 w) + (((-1)) * (q12 w))) * (((p13 w) + (((-1)) * (q13 w))) * (1)))))) (1089/64) ((-(91839/5440))) ((-(579787/16320))) (3731506823/2774400) ((-(328941001/832320))) (1173956507/4161600) :=
    (h28.add h31).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h32.congr_fun fun w => ?_
  simp only [Bil]; try ring

lemma jet_12_m23 : Jet2 (fun w => Bil (U w) (V w) (S12 w) (T12 w) (p12 w) (q12 w) (S23 w) (T23 w) (-p23 w) (-q23 w)) (511/64) ((-(511/192))) (511/192) (61079987/8323200) (47571517/104040) (38928137/8323200) := by
  have h1 : Jet2 (fun w => ((p12 w) + (q12 w))) ((-(255/8))) (289/4) (8) ((-(799/8))) (0) ((-4)) :=
    (jet_p12.add jet_q12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => (((-1)) * (q12 w))) (30) ((-68)) ((-4)) (94) ((-8)) ((-2)) :=
    ((Jet2.const ((-1))).mul jet_q12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => ((p12 w) + (((-1)) * (q12 w)))) (225/8) ((-(255/4))) (0) (705/8) ((-16)) ((-8)) :=
    (jet_p12.add h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => ((p23 w) + (q23 w))) ((-(255/8))) ((-8)) ((-(289/4))) (4) (0) ((-(221/8))) :=
    (jet_p23.add jet_q23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => (((p23 w) + (q23 w)) * ((-1)))) (255/8) (8) (289/4) ((-4)) (0) (221/8) :=
    (h4.mul (Jet2.const ((-1)))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Jet2 (fun w => (((-1)) * (q23 w))) (15/8) (4) (17/4) (2) (8) (13/8) :=
    ((Jet2.const ((-1))).mul jet_q23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Jet2 (fun w => ((p23 w) + (((-1)) * (q23 w)))) ((-(225/8))) (0) ((-(255/4))) (8) (16) ((-(195/8))) :=
    (jet_p23.add h6).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Jet2 (fun w => (((p23 w) + (((-1)) * (q23 w))) * ((-1)))) (225/8) (0) (255/4) ((-8)) ((-16)) (195/8) :=
    (h7.mul (Jet2.const ((-1)))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Jet2 (fun w => ((S12 w) * (S23 w))) (25/4) ((-5)) ((-(5/4))) (7) (5) (13/4) :=
    (jet_S12.mul jet_S23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Jet2 (fun w => ((T12 w) * (T23 w))) (25/4) (5/4) (5) (2) (5) (2) :=
    (jet_T12.mul jet_T23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Jet2 (fun w => (((S12 w) * (S23 w)) + ((T12 w) * (T23 w)))) (25/2) ((-(15/4))) (15/4) (9) (10) (21/4) :=
    (h9.add h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Jet2 (fun w => ((((S12 w) * (S23 w)) + ((T12 w) * (T23 w))) * (16/255))) (40/51) ((-(4/17))) (4/17) (48/85) (32/51) (28/85) :=
    (h11.mul (Jet2.const (16/255))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : Jet2 (fun w => ((Gu (U w) (V w)) * ((((S12 w) * (S23 w)) + ((T12 w) * (T23 w))) * (16/255)))) (25) (5435/816) ((-(5435/816))) (299889/9248) (2749057/41616) (1084457/27744) :=
    (jet_Gu.mul h12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Jet2 (fun w => (((-1)) * ((T12 w) * (T23 w)))) ((-(25/4))) ((-(5/4))) ((-5)) ((-2)) ((-5)) ((-2)) :=
    ((Jet2.const ((-1))).mul h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : Jet2 (fun w => (((S12 w) * (S23 w)) + (((-1)) * ((T12 w) * (T23 w))))) (0) ((-(25/4))) ((-(25/4))) (5) (0) (5/4) :=
    (h9.add h14).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Jet2 (fun w => ((((S12 w) * (S23 w)) + (((-1)) * ((T12 w) * (T23 w)))) * (16/225))) (0) ((-(4/9))) ((-(4/9))) (16/45) (0) (4/45) :=
    (h15.mul (Jet2.const (16/225))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : Jet2 (fun w => ((Gv (U w) (V w)) * ((((S12 w) * (S23 w)) + (((-1)) * ((T12 w) * (T23 w)))) * (16/225)))) (0) (0) (0) (4489/288) (4489/144) (4489/288) :=
    (jet_Gv.mul h16).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : Jet2 (fun w => (((Gu (U w) (V w)) * ((((S12 w) * (S23 w)) + ((T12 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S23 w)) + (((-1)) * ((T12 w) * (T23 w)))) * (16/225))))) (25) (5435/816) ((-(5435/816))) (1998161/41616) (2023189/20808) (1137673/20808) :=
    (h13.add h17).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : Jet2 (fun w => ((Guu (U w)) * (64/65025))) ((-(2311/130050))) ((-(589471/22108500))) (589471/22108500) (169888879/663255000) ((-(589838864/1409416875))) (152204749/663255000) :=
    (jet_Guu.mul (Jet2.const (64/65025))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : Jet2 (fun w => (((p12 w) + (q12 w)) * (((p23 w) + (q23 w)) * ((-1))))) ((-(65025/64))) (65535/32) ((-(65535/32))) ((-(158593/64))) (84545/16) ((-(27523/64))) :=
    (h1.mul h5).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : Jet2 (fun w => (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p23 w) + (q23 w)) * ((-1)))))) (2311/128) ((-(121459/13056))) (121459/13056) ((-(9016227701/33292800))) (1833231743/4161600) ((-(9325948151/33292800))) :=
    (h19.mul h20).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 : Jet2 (fun w => ((((Gu (U w) (V w)) * ((((S12 w) * (S23 w)) + ((T12 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S23 w)) + (((-1)) * ((T12 w) * (T23 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p23 w) + (q23 w)) * ((-1))))))) (5511/128) ((-(34499/13056))) (34499/13056) ((-(7417698901/33292800))) (2237869543/4161600) ((-(7505671351/33292800))) :=
    (h18.add h21).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : Jet2 (fun w => ((Guv (V w)) * (64/57375))) (0) (5190529/58522500) (5190529/58522500) ((-(254335921/1755675000))) (0) (98620051/1755675000) :=
    (jet_Guv.mul (Jet2.const (64/57375))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : Jet2 (fun w => (((p12 w) + (q12 w)) * (((p23 w) + (((-1)) * (q23 w))) * ((-1))))) ((-(57375/64))) (65025/32) ((-(57825/32))) ((-(163455/64))) (81855/16) ((-(24285/64))) :=
    (h1.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : Jet2 (fun w => ((((p23 w) + (q23 w)) * ((-1))) * ((p12 w) + (((-1)) * (q12 w))))) (57375/64) ((-(57825/32))) (65025/32) (139935/64) ((-(81855/16))) (33405/64) :=
    (h5.mul h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 : Jet2 (fun w => ((((p12 w) + (q12 w)) * (((p23 w) + (((-1)) * (q23 w))) * ((-1)))) + ((((p23 w) + (q23 w)) * ((-1))) * ((p12 w) + (((-1)) * (q12 w)))))) (0) (225) (225) ((-(735/2))) (0) (285/2) :=
    (h24.add h25).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h27 : Jet2 (fun w => (((Guv (V w)) * (64/57375)) * ((((p12 w) + (q12 w)) * (((p23 w) + (((-1)) * (q23 w))) * ((-1)))) + ((((p23 w) + (q23 w)) * ((-1))) * ((p12 w) + (((-1)) * (q12 w))))))) (0) (0) (0) (5190529/260100) (5190529/130050) (5190529/260100) :=
    (h23.mul h26).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 : Jet2 (fun w => (((((Gu (U w) (V w)) * ((((S12 w) * (S23 w)) + ((T12 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S23 w)) + (((-1)) * ((T12 w) * (T23 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p23 w) + (q23 w)) * ((-1)))))) + (((Guv (V w)) * (64/57375)) * ((((p12 w) + (q12 w)) * (((p23 w) + (((-1)) * (q23 w))) * ((-1)))) + ((((p23 w) + (q23 w)) * ((-1))) * ((p12 w) + (((-1)) * (q12 w)))))))) (5511/128) ((-(34499/13056))) (34499/13056) ((-(6753311189/33292800))) (801322157/1387200) ((-(6841283639/33292800))) :=
    (h22.add h27).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h29 : Jet2 (fun w => ((Gvv (U w)) * (64/50625))) ((-(4489/101250))) ((-(5190529/51637500))) (5190529/51637500) (254335921/1549125000) (83048464/3291890625) (98620051/1549125000) :=
    (jet_Gvv.mul (Jet2.const (64/50625))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 : Jet2 (fun w => (((p12 w) + (((-1)) * (q12 w))) * (((p23 w) + (((-1)) * (q23 w))) * ((-1))))) (50625/64) ((-(57375/32))) (57375/32) (144225/64) ((-(79425/16))) (29475/64) :=
    (h3.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 : Jet2 (fun w => (((Gvv (U w)) * (64/50625)) * (((p12 w) + (((-1)) * (q12 w))) * (((p23 w) + (((-1)) * (q23 w))) * ((-1)))))) ((-(4489/128))) ((-(83/4352))) (83/4352) (411625361/1958400) ((-(501105791/4161600))) (411588011/1958400) :=
    (h29.mul h30).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 : Jet2 (fun w => ((((((Gu (U w) (V w)) * ((((S12 w) * (S23 w)) + ((T12 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S12 w) * (S23 w)) + (((-1)) * ((T12 w) * (T23 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p12 w) + (q12 w)) * (((p23 w) + (q23 w)) * ((-1)))))) + (((Guv (V w)) * (64/57375)) * ((((p12 w) + (q12 w)) * (((p23 w) + (((-1)) * (q23 w))) * ((-1)))) + ((((p23 w) + (q23 w)) * ((-1))) * ((p12 w) + (((-1)) * (q12 w))))))) + (((Gvv (U w)) * (64/50625)) * (((p12 w) + (((-1)) * (q12 w))) * (((p23 w) + (((-1)) * (q23 w))) * ((-1))))))) (511/64) ((-(511/192))) (511/192) (61079987/8323200) (47571517/104040) (38928137/8323200) :=
    (h28.add h31).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h32.congr_fun fun w => ?_
  simp only [Bil]; try ring

lemma jet_13_23 : Jet2 (fun w => Bil (U w) (V w) (S13 w) (T13 w) (p13 w) (q13 w) (S23 w) (T23 w) (p23 w) (q23 w)) (1089/64) (579787/16320) (91839/5440) (513055411/2080800) ((-(328941001/832320))) (3684668933/2774400) := by
  have h1 : Jet2 (fun w => ((p13 w) + (q13 w))) ((-(255/4))) (257/4) ((-(257/4))) ((-(767/8))) (0) ((-(253/8))) :=
    (jet_p13.add jet_q13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Jet2 (fun w => (((-1)) * (q13 w))) (255/8) ((-64)) (1/4) (96) (0) ((-(3/8))) :=
    ((Jet2.const ((-1))).mul jet_q13).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Jet2 (fun w => ((p13 w) + (((-1)) * (q13 w)))) (0) ((-(255/4))) ((-(255/4))) (769/8) (0) ((-(259/8))) :=
    (jet_p13.add h2).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Jet2 (fun w => ((p23 w) + (q23 w))) ((-(255/8))) ((-8)) ((-(289/4))) (4) (0) ((-(221/8))) :=
    (jet_p23.add jet_q23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Jet2 (fun w => (((p23 w) + (q23 w)) * (1))) ((-(255/8))) ((-8)) ((-(289/4))) (4) (0) ((-(221/8))) :=
    (h4.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Jet2 (fun w => (((-1)) * (q23 w))) (15/8) (4) (17/4) (2) (8) (13/8) :=
    ((Jet2.const ((-1))).mul jet_q23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Jet2 (fun w => ((p23 w) + (((-1)) * (q23 w)))) ((-(225/8))) (0) ((-(255/4))) (8) (16) ((-(195/8))) :=
    (jet_p23.add h6).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Jet2 (fun w => (((p23 w) + (((-1)) * (q23 w))) * (1))) ((-(225/8))) (0) ((-(255/4))) (8) (16) ((-(195/8))) :=
    (h7.mul (Jet2.const (1))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Jet2 (fun w => ((S13 w) * (S23 w))) (85/4) ((-3)) (131/4) (4) (1) (65/4) :=
    (jet_S13.mul jet_S23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Jet2 (fun w => ((T13 w) * (T23 w))) (85/16) ((-(3/4))) (23/8) (1) (1) (19/16) :=
    (jet_T13.mul jet_T23).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Jet2 (fun w => (((S13 w) * (S23 w)) + ((T13 w) * (T23 w)))) (425/16) ((-(15/4))) (285/8) (5) (2) (279/16) :=
    (h9.add h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Jet2 (fun w => ((((S13 w) * (S23 w)) + ((T13 w) * (T23 w))) * (16/255))) (5/3) ((-(4/17))) (38/17) (16/51) (32/255) (93/85) :=
    (h11.mul (Jet2.const (16/255))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : Jet2 (fun w => ((Gu (U w) (V w)) * ((((S13 w) * (S23 w)) + ((T13 w) * (T23 w))) * (16/255)))) (425/8) (8675/384) (15805/384) (727/16) (18493/144) (24689/384) :=
    (jet_Gu.mul h12).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Jet2 (fun w => (((-1)) * ((T13 w) * (T23 w)))) ((-(85/16))) (3/4) ((-(23/8))) ((-1)) ((-1)) ((-(19/16))) :=
    ((Jet2.const ((-1))).mul h10).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : Jet2 (fun w => (((S13 w) * (S23 w)) + (((-1)) * ((T13 w) * (T23 w))))) (255/16) ((-(9/4))) (239/8) (3) (0) (241/16) :=
    (h9.add h14).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Jet2 (fun w => ((((S13 w) * (S23 w)) + (((-1)) * ((T13 w) * (T23 w)))) * (16/225))) (17/15) ((-(4/25))) (478/225) (16/75) (0) (241/225) :=
    (h15.mul (Jet2.const (16/225))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : Jet2 (fun w => ((Gv (U w) (V w)) * ((((S13 w) * (S23 w)) + (((-1)) * ((T13 w) * (T23 w)))) * (16/225)))) (0) ((-(76313/1920))) ((-(76313/1920))) ((-(70499/3600))) ((-(992069/14400))) ((-(91817/9600))) :=
    (jet_Gv.mul h16).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : Jet2 (fun w => (((Gu (U w) (V w)) * ((((S13 w) * (S23 w)) + ((T13 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S13 w) * (S23 w)) + (((-1)) * ((T13 w) * (T23 w)))) * (16/225))))) (425/8) ((-(16469/960))) (113/80) (23269/900) (857231/14400) (5473/100) :=
    (h13.add h17).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : Jet2 (fun w => ((Guu (U w)) * (64/65025))) ((-(2311/130050))) ((-(589471/22108500))) (589471/22108500) (169888879/663255000) ((-(589838864/1409416875))) (152204749/663255000) :=
    (jet_Guu.mul (Jet2.const (64/65025))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : Jet2 (fun w => (((p13 w) + (q13 w)) * (((p23 w) + (q23 w)) * (1)))) (65025/32) ((-(49215/32))) (212925/32) (146369/64) ((-(66049/16))) (474317/64) :=
    (h1.mul h5).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h21 : Jet2 (fun w => (((Guu (U w)) * (64/65025)) * (((p13 w) + (q13 w)) * (((p23 w) + (q23 w)) * (1))))) ((-(2311/64))) ((-(51551/1920))) ((-(2090957/32640))) (8670422729/16646400) ((-(1035679747/1040400))) (1704679747/3329280) :=
    (h19.mul h20).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 : Jet2 (fun w => ((((Gu (U w) (V w)) * ((((S13 w) * (S23 w)) + ((T13 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S13 w) * (S23 w)) + (((-1)) * ((T13 w) * (T23 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p13 w) + (q13 w)) * (((p23 w) + (q23 w)) * (1)))))) (1089/64) ((-(28163/640))) ((-(2044853/32640))) (3033602051/5548800) ((-(3894979229/4161600))) (9434456207/16646400) :=
    (h18.add h21).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : Jet2 (fun w => ((Guv (V w)) * (64/57375))) (0) (5190529/58522500) (5190529/58522500) ((-(254335921/1755675000))) (0) (98620051/1755675000) :=
    (jet_Guv.mul (Jet2.const (64/57375))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : Jet2 (fun w => (((p13 w) + (q13 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1)))) (57375/32) ((-(57825/32))) (187875/32) (139935/64) ((-(81855/16))) (418515/64) :=
    (h1.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : Jet2 (fun w => ((((p23 w) + (q23 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w))))) (0) (65025/32) (65025/32) ((-(163455/64))) (81855/16) (360825/64) :=
    (h5.mul h3).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 : Jet2 (fun w => ((((p13 w) + (q13 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1))) + ((((p23 w) + (q23 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w)))))) (57375/32) (225) (63225/8) ((-(735/2))) (0) (194835/16) :=
    (h24.add h25).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h27 : Jet2 (fun w => (((Guv (V w)) * (64/57375)) * ((((p13 w) + (q13 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1))) + ((((p23 w) + (q23 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w))))))) (0) (5190529/32640) (5190529/32640) ((-(3991516801/16646400))) (5190529/7200) (4448283353/5548800) :=
    (h23.mul h26).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 : Jet2 (fun w => (((((Gu (U w) (V w)) * ((((S13 w) * (S23 w)) + ((T13 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S13 w) * (S23 w)) + (((-1)) * ((T13 w) * (T23 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p13 w) + (q13 w)) * (((p23 w) + (q23 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p13 w) + (q13 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1))) + ((((p23 w) + (q23 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w)))))))) (1089/64) (469277/4080) (786419/8160) (638661169/2080800) ((-(99428163/462400))) (11389653133/8323200) :=
    (h22.add h27).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h29 : Jet2 (fun w => ((Gvv (U w)) * (64/50625))) ((-(4489/101250))) ((-(5190529/51637500))) (5190529/51637500) (254335921/1549125000) (83048464/3291890625) (98620051/1549125000) :=
    (jet_Gvv.mul (Jet2.const (64/50625))).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 : Jet2 (fun w => (((p13 w) + (((-1)) * (q13 w))) * (((p23 w) + (((-1)) * (q23 w))) * (1)))) (0) (57375/32) (57375/32) ((-(173025/64))) (65025/16) (318375/64) :=
    (h3.mul h8).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 : Jet2 (fun w => (((Gvv (U w)) * (64/50625)) * (((p13 w) + (((-1)) * (q13 w))) * (((p23 w) + (((-1)) * (q23 w))) * (1))))) (0) ((-(76313/960))) ((-(76313/960))) ((-(72437/1200))) ((-(1297321/7200))) ((-(580703/14400))) :=
    (h29.mul h30).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 : Jet2 (fun w => ((((((Gu (U w) (V w)) * ((((S13 w) * (S23 w)) + ((T13 w) * (T23 w))) * (16/255))) + ((Gv (U w) (V w)) * ((((S13 w) * (S23 w)) + (((-1)) * ((T13 w) * (T23 w)))) * (16/225)))) + (((Guu (U w)) * (64/65025)) * (((p13 w) + (q13 w)) * (((p23 w) + (q23 w)) * (1))))) + (((Guv (V w)) * (64/57375)) * ((((p13 w) + (q13 w)) * (((p23 w) + (((-1)) * (q23 w))) * (1))) + ((((p23 w) + (q23 w)) * (1)) * ((p13 w) + (((-1)) * (q13 w))))))) + (((Gvv (U w)) * (64/50625)) * (((p13 w) + (((-1)) * (q13 w))) * (((p23 w) + (((-1)) * (q23 w))) * (1)))))) (1089/64) (579787/16320) (91839/5440) (513055411/2080800) ((-(328941001/832320))) (3684668933/2774400) :=
    (h28.add h31).congr_coeff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine h32.congr_fun fun w => ?_
  simp only [Bil]; try ring

/-- All sign conditions hold near the base point. -/
theorem eventually_signs : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ),
    0 < 16 / 255 * Gu (U w) (V w) + 16 / 225 * Gv (U w) (V w) ∧
    0 < 16 / 255 * Gu (U w) (V w) - 16 / 225 * Gv (U w) (V w) ∧
    0 ≤ Bil (U w) (V w) (S12 w) (T12 w) (p12 w) (q12 w) (S12 w) (T12 w) (p12 w) (q12 w) ∧
    0 ≤ Bil (U w) (V w) (S13 w) (T13 w) (p13 w) (q13 w) (S13 w) (T13 w) (p13 w) (q13 w) ∧
    0 ≤ Bil (U w) (V w) (S23 w) (T23 w) (p23 w) (q23 w) (S23 w) (T23 w) (p23 w) (q23 w) ∧
    0 ≤ Bil (U w) (V w) (S12 w) (T12 w) (p12 w) (q12 w) (S13 w) (T13 w) (p13 w) (q13 w) ∧
    0 ≤ Bil (U w) (V w) (S12 w) (T12 w) (p12 w) (q12 w) (S23 w) (T23 w) (-p23 w) (-q23 w) ∧
    0 ≤ Bil (U w) (V w) (S13 w) (T13 w) (p13 w) (q13 w) (S23 w) (T23 w) (p23 w) (q23 w) := by
  filter_upwards [jet_ca.eventually_pos (by norm_num), jet_cb.eventually_pos (by norm_num),
    jet_12_12.eventually_nonneg (by norm_num) (by norm_num),
    jet_13_13.eventually_pos (by norm_num),
    jet_23_23.eventually_nonneg (by norm_num) (by norm_num),
    jet_12_13.eventually_pos (by norm_num), jet_12_m23.eventually_pos (by norm_num),
    jet_13_23.eventually_pos (by norm_num)] with w h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4.le, h5, h6.le, h7.le, h8.le⟩

end Base
end Morrey
