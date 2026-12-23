import Mathlib
import Compressible.Field
import Compressible.LamJet

/-! # Fourth-order expansions of the invariants of the perturbed gradient

Generated file; every identity is checked by Lean. -/

open Matrix

namespace Morrey


/-- The perturbed gradient. -/
noncomputable def FF (ε : ℝ) (w : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ := F0 + GF ε w

lemma JE.quad (c : ℝ) {f₁ f₂ : ℝ × ℝ → ℝ} (h1 : Bd fun _ => f₁) (h2 : Bd fun _ => f₂) :
    JE (fun ε w => c + ε * f₁ w + ε ^ 2 * f₂ w) (fun _ => c) f₁ f₂ (fun _ => 0) (fun _ => 0) :=
  ⟨Bd.const c, h1, h2, Bd.const 0, Bd.const 0, fun _ _ => 0, Bd.const 0, fun ε w => by ring⟩

lemma JE.poly4 {f₀ f₁ f₂ f₃ f₄ : ℝ × ℝ → ℝ} (h0 : Bd fun _ => f₀) (h1 : Bd fun _ => f₁)
    (h2 : Bd fun _ => f₂) (h3 : Bd fun _ => f₃) (h4 : Bd fun _ => f₄) :
    JE (fun ε w => f₀ w + ε * f₁ w + ε ^ 2 * f₂ w + ε ^ 3 * f₃ w + ε ^ 4 * f₄ w) f₀ f₁ f₂ f₃ f₄ :=
  ⟨h0, h1, h2, h3, h4, fun _ _ => 0, Bd.const 0, fun ε w => by ring⟩

theorem je_F00 : JE (fun ε w => FF ε w 0 0) (fun _ => 1)
    (fun w => (1) * (fa w)) (fun w => (-10570 / 1047) * (fd w) + (1770827 / 12181545) * (fc w)) (fun _ => 0) (fun _ => 0) := by
  refine (JE.quad 1 (f₁ := fun w => (1) * (fa w)) (f₂ := fun w => (-10570 / 1047) * (fd w) + (1770827 / 12181545) * (fc w))
    ((Bd.const (1)).mul bd_fa) (((Bd.const (-10570 / 1047)).mul bd_fd).add ((Bd.const (1770827 / 12181545)).mul bd_fc))).congr (fun ε w => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp [FF, F0, GF, vecMulVec_apply, c1, b1, c2, b2, cp, bp, cm, bm]
  all_goals first | ring1 | (left; ring1)

theorem je_F01 : JE (fun ε w => FF ε w 0 1) (fun _ => 0)
    (fun w => (1) * (fa w)) (fun w => (3541654 / 12181545) * (fc w)) (fun _ => 0) (fun _ => 0) := by
  refine (JE.quad 0 (f₁ := fun w => (1) * (fa w)) (f₂ := fun w => (3541654 / 12181545) * (fc w))
    ((Bd.const (1)).mul bd_fa) ((Bd.const (3541654 / 12181545)).mul bd_fc)).congr (fun ε w => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp [FF, F0, GF, vecMulVec_apply, c1, b1, c2, b2, cp, bp, cm, bm]
  all_goals first | ring1 | (left; ring1)

theorem je_F02 : JE (fun ε w => FF ε w 0 2) (fun _ => 0)
    (fun w => 0) (fun w => (10570 / 1047) * (fd w) + (1770827 / 12181545) * (fc w)) (fun _ => 0) (fun _ => 0) := by
  refine (JE.quad 0 (f₁ := fun w => 0) (f₂ := fun w => (10570 / 1047) * (fd w) + (1770827 / 12181545) * (fc w))
    (Bd.const 0) (((Bd.const (10570 / 1047)).mul bd_fd).add ((Bd.const (1770827 / 12181545)).mul bd_fc))).congr (fun ε w => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp [FF, F0, GF, vecMulVec_apply, c1, b1, c2, b2, cp, bp, cm, bm]
  all_goals first | ring1 | (left; ring1)

theorem je_F10 : JE (fun ε w => FF ε w 1 0) (fun _ => 0)
    (fun w => (-1) * (fa w)) (fun w => (-149 / 2200) * (fd w) + (-78055259 / 243630900) * (fc w)) (fun _ => 0) (fun _ => 0) := by
  refine (JE.quad 0 (f₁ := fun w => (-1) * (fa w)) (f₂ := fun w => (-149 / 2200) * (fd w) + (-78055259 / 243630900) * (fc w))
    ((Bd.const (-1)).mul bd_fa) (((Bd.const (-149 / 2200)).mul bd_fd).add ((Bd.const (-78055259 / 243630900)).mul bd_fc))).congr (fun ε w => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp [FF, F0, GF, vecMulVec_apply, c1, b1, c2, b2, cp, bp, cm, bm]
  all_goals first | ring1 | (left; ring1)

theorem je_F11 : JE (fun ε w => FF ε w 1 1) (fun _ => 2)
    (fun w => (1) * (fb w) + (-1) * (fa w)) (fun w => (-78055259 / 121815450) * (fc w)) (fun _ => 0) (fun _ => 0) := by
  refine (JE.quad 2 (f₁ := fun w => (1) * (fb w) + (-1) * (fa w)) (f₂ := fun w => (-78055259 / 121815450) * (fc w))
    (((Bd.const (1)).mul bd_fb).add ((Bd.const (-1)).mul bd_fa)) ((Bd.const (-78055259 / 121815450)).mul bd_fc)).congr (fun ε w => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp [FF, F0, GF, vecMulVec_apply, c1, b1, c2, b2, cp, bp, cm, bm]
  all_goals first | ring1 | (left; ring1)

theorem je_F12 : JE (fun ε w => FF ε w 1 2) (fun _ => 0)
    (fun w => (1) * (fb w)) (fun w => (149 / 2200) * (fd w) + (-78055259 / 243630900) * (fc w)) (fun _ => 0) (fun _ => 0) := by
  refine (JE.quad 0 (f₁ := fun w => (1) * (fb w)) (f₂ := fun w => (149 / 2200) * (fd w) + (-78055259 / 243630900) * (fc w))
    ((Bd.const (1)).mul bd_fb) (((Bd.const (149 / 2200)).mul bd_fd).add ((Bd.const (-78055259 / 243630900)).mul bd_fc))).congr (fun ε w => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp [FF, F0, GF, vecMulVec_apply, c1, b1, c2, b2, cp, bp, cm, bm]
  all_goals first | ring1 | (left; ring1)

theorem je_F20 : JE (fun ε w => FF ε w 2 0) (fun _ => 0)
    (fun w => 0) (fun w => (-51152 / 5235) * (fd w) + (5402477 / 36544635) * (fc w)) (fun _ => 0) (fun _ => 0) := by
  refine (JE.quad 0 (f₁ := fun w => 0) (f₂ := fun w => (-51152 / 5235) * (fd w) + (5402477 / 36544635) * (fc w))
    (Bd.const 0) (((Bd.const (-51152 / 5235)).mul bd_fd).add ((Bd.const (5402477 / 36544635)).mul bd_fc))).congr (fun ε w => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp [FF, F0, GF, vecMulVec_apply, c1, b1, c2, b2, cp, bp, cm, bm]
  all_goals first | ring1 | (left; ring1)

theorem je_F21 : JE (fun ε w => FF ε w 2 1) (fun _ => 0)
    (fun w => (-1) * (fb w)) (fun w => (10804954 / 36544635) * (fc w)) (fun _ => 0) (fun _ => 0) := by
  refine (JE.quad 0 (f₁ := fun w => (-1) * (fb w)) (f₂ := fun w => (10804954 / 36544635) * (fc w))
    ((Bd.const (-1)).mul bd_fb) ((Bd.const (10804954 / 36544635)).mul bd_fc)).congr (fun ε w => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp [FF, F0, GF, vecMulVec_apply, c1, b1, c2, b2, cp, bp, cm, bm]
  all_goals first | ring1 | (left; ring1)

theorem je_F22 : JE (fun ε w => FF ε w 2 2) (fun _ => 3)
    (fun w => (-1) * (fb w)) (fun w => (51152 / 5235) * (fd w) + (5402477 / 36544635) * (fc w)) (fun _ => 0) (fun _ => 0) := by
  refine (JE.quad 3 (f₁ := fun w => (-1) * (fb w)) (f₂ := fun w => (51152 / 5235) * (fd w) + (5402477 / 36544635) * (fc w))
    ((Bd.const (-1)).mul bd_fb) (((Bd.const (51152 / 5235)).mul bd_fd).add ((Bd.const (5402477 / 36544635)).mul bd_fc))).congr (fun ε w => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp [FF, F0, GF, vecMulVec_apply, c1, b1, c2, b2, cp, bp, cm, bm]
  all_goals first | ring1 | (left; ring1)

theorem je_frob : JE (fun ε w => frobSq (FF ε w))
    (fun w => (14))
    (fun w => (-2) * (fb w) + (-2) * (fa w))
    (fun w => (201212 / 5235) * (fd w) + (-28125826 / 20302575) * (fc w) + (4) * (fb w * fb w)
       + (-2) * (fa w * fb w) + (4) * (fa w * fa w))
    (fun w => (-22350877 / 1151700) * (fb w * fd w) + (-342215317 / 121815450) * (fb w * fc w)
       + (-23097997 / 1151700) * (fa w * fd w) + (37823933 / 13535050) * (fa w * fc w))
    (fun w => (1047332500270409 / 2652825780000) * (fd w * fd w)
       + (77797295962369729 / 89034023152215000) * (fc w * fc w)) := by
  refine ((((((((((je_F00.mul je_F00).add (je_F01.mul je_F01)).add (je_F02.mul je_F02)).add (je_F10.mul je_F10)).add (je_F11.mul je_F11)).add (je_F12.mul je_F12)).add (je_F20.mul je_F20)).add (je_F21.mul je_F21)).add (je_F22.mul je_F22))).congr
    (fun ε w => by simp [frobSq, Fin.sum_univ_three]; ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_m0101 : JE (fun ε w => FF ε w 0 0 * FF ε w 1 1 - FF ε w 0 1 * FF ε w 1 0)
    (fun w => (2))
    (fun w => (1) * (fb w) + (1) * (fa w))
    (fun w => (-21140 / 1047) * (fd w) + (-42638719 / 121815450) * (fc w) + (1) * (fa w * fb w))
    (fun w => (-10570 / 1047) * (fb w * fd w) + (1770827 / 12181545) * (fb w * fc w)
       + (23410003 / 2303400) * (fa w * fd w) + (-42638719 / 243630900) * (fa w * fc w))
    (fun w => (91031103963781 / 14029485376500) * (fc w * fd w)) := by
  refine ((je_F00.mul je_F11).add ((JE.const (-1)).mul (je_F01.mul je_F10))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_m0102 : JE (fun ε w => FF ε w 0 0 * FF ε w 1 2 - FF ε w 0 2 * FF ε w 1 0)
    (fun w => 0)
    (fun w => (1) * (fb w))
    (fun w => (149 / 2200) * (fd w) + (-78055259 / 243630900) * (fc w) + (1) * (fa w * fb w))
    (fun w => (-10570 / 1047) * (fb w * fd w) + (1770827 / 12181545) * (fb w * fc w)
       + (23410003 / 2303400) * (fa w * fd w) + (-42638719 / 243630900) * (fa w * fc w))
    (fun w => (91031103963781 / 14029485376500) * (fc w * fd w)) := by
  refine ((je_F00.mul je_F12).add ((JE.const (-1)).mul (je_F02.mul je_F10))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_m0112 : JE (fun ε w => FF ε w 0 1 * FF ε w 1 2 - FF ε w 0 2 * FF ε w 1 1)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-21140 / 1047) * (fd w) + (-3541654 / 12181545) * (fc w) + (1) * (fa w * fb w))
    (fun w => (-10570 / 1047) * (fb w * fd w) + (1770827 / 12181545) * (fb w * fc w)
       + (23410003 / 2303400) * (fa w * fd w) + (-42638719 / 243630900) * (fa w * fc w))
    (fun w => (91031103963781 / 14029485376500) * (fc w * fd w)) := by
  refine ((je_F01.mul je_F12).add ((JE.const (-1)).mul (je_F02.mul je_F11))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_m0201 : JE (fun ε w => FF ε w 0 0 * FF ε w 2 1 - FF ε w 0 1 * FF ε w 2 0)
    (fun w => 0)
    (fun w => (-1) * (fb w))
    (fun w => (10804954 / 36544635) * (fc w) + (-1) * (fa w * fb w))
    (fun w => (10570 / 1047) * (fb w * fd w) + (-1770827 / 12181545) * (fb w * fc w)
       + (51152 / 5235) * (fa w * fd w) + (5402477 / 36544635) * (fa w * fc w))
    (fun w => (-27553762676 / 191311164225) * (fc w * fd w)) := by
  refine ((je_F00.mul je_F21).add ((JE.const (-1)).mul (je_F01.mul je_F20))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_m0202 : JE (fun ε w => FF ε w 0 0 * FF ε w 2 2 - FF ε w 0 2 * FF ε w 2 0)
    (fun w => (3))
    (fun w => (-1) * (fb w) + (3) * (fa w))
    (fun w => (-107398 / 5235) * (fd w) + (4267984 / 7308927) * (fc w) + (-1) * (fa w * fb w))
    (fun w => (10570 / 1047) * (fb w * fd w) + (-1770827 / 12181545) * (fb w * fc w)
       + (51152 / 5235) * (fa w * fd w) + (5402477 / 36544635) * (fa w * fc w))
    (fun w => (-27553762676 / 191311164225) * (fc w * fd w)) := by
  refine ((je_F00.mul je_F22).add ((JE.const (-1)).mul (je_F02.mul je_F20))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_m0212 : JE (fun ε w => FF ε w 0 1 * FF ε w 2 2 - FF ε w 0 2 * FF ε w 2 1)
    (fun w => 0)
    (fun w => (3) * (fa w))
    (fun w => (3541654 / 4060515) * (fc w) + (-1) * (fa w * fb w))
    (fun w => (10570 / 1047) * (fb w * fd w) + (-1770827 / 12181545) * (fb w * fc w)
       + (51152 / 5235) * (fa w * fd w) + (5402477 / 36544635) * (fa w * fc w))
    (fun w => (-27553762676 / 191311164225) * (fc w * fd w)) := by
  refine ((je_F01.mul je_F22).add ((JE.const (-1)).mul (je_F02.mul je_F21))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_m1201 : JE (fun ε w => FF ε w 1 0 * FF ε w 2 1 - FF ε w 1 1 * FF ε w 2 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (102304 / 5235) * (fd w) + (-10804954 / 36544635) * (fc w) + (1) * (fa w * fb w))
    (fun w => (22662883 / 2303400) * (fb w * fd w) + (126116237 / 730892700) * (fb w * fc w)
       + (-51152 / 5235) * (fa w * fd w) + (-5402477 / 36544635) * (fa w * fc w))
    (fun w => (-88119951590573 / 14029485376500) * (fc w * fd w)) := by
  refine ((je_F10.mul je_F21).add ((JE.const (-1)).mul (je_F11.mul je_F20))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_m1202 : JE (fun ε w => FF ε w 1 0 * FF ε w 2 2 - FF ε w 1 2 * FF ε w 2 0)
    (fun w => 0)
    (fun w => (-3) * (fa w))
    (fun w => (-447 / 2200) * (fd w) + (-78055259 / 81210300) * (fc w) + (1) * (fa w * fb w))
    (fun w => (22662883 / 2303400) * (fb w * fd w) + (126116237 / 730892700) * (fb w * fc w)
       + (-51152 / 5235) * (fa w * fd w) + (-5402477 / 36544635) * (fa w * fc w))
    (fun w => (-88119951590573 / 14029485376500) * (fc w * fd w)) := by
  refine ((je_F10.mul je_F22).add ((JE.const (-1)).mul (je_F12.mul je_F20))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_m1212 : JE (fun ε w => FF ε w 1 1 * FF ε w 2 2 - FF ε w 1 2 * FF ε w 2 1)
    (fun w => (6))
    (fun w => (1) * (fb w) + (-3) * (fa w))
    (fun w => (102304 / 5235) * (fd w) + (-594447791 / 365446350) * (fc w) + (1) * (fa w * fb w))
    (fun w => (22662883 / 2303400) * (fb w * fd w) + (126116237 / 730892700) * (fb w * fc w)
       + (-51152 / 5235) * (fa w * fd w) + (-5402477 / 36544635) * (fa w * fc w))
    (fun w => (-88119951590573 / 14029485376500) * (fc w * fd w)) := by
  refine ((je_F11.mul je_F22).add ((JE.const (-1)).mul (je_F12.mul je_F21))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_min2 : JE (fun ε w => min2 (FF ε w))
    (fun w => (49))
    (fun w => (10) * (fb w) + (-14) * (fa w))
    (fun w => (32092 / 1047) * (fd w) + (-212154764 / 12181545) * (fc w) + (5) * (fb w * fb w)
       + (37) * (fa w * fa w))
    (fun w => (68382727 / 383900) * (fb w * fd w) + (-1671343351 / 365446350) * (fb w * fc w)
       + (-10382159 / 34900) * (fa w * fd w) + (892361539 / 40605150) * (fa w * fc w)
       + (10) * (fa w * fb w * fb w) + (-22) * (fa w * fa w * fb w))
    (fun w => (1061175504224969 / 530565156000) * (fd w * fd w)
       + (-12958176653725249 / 105221140323750) * (fc w * fd w)
       + (275437275796787941 / 53420413891329000) * (fc w * fc w)
       + (-23451039 / 383900) * (fb w * fb w * fd w)
       + (551114717 / 365446350) * (fb w * fb w * fc w)
       + (591117 / 191950) * (fa w * fb w * fd w)
       + (-198610366 / 12181545) * (fa w * fb w * fc w)
       + (293492563 / 1151700) * (fa w * fa w * fd w)
       + (129853147 / 40605150) * (fa w * fa w * fc w) + (9) * (fa w * fa w * fb w * fb w)) := by
  refine ((((((((((je_m0101.mul je_m0101).add (je_m0102.mul je_m0102)).add (je_m0112.mul je_m0112)).add (je_m0201.mul je_m0201)).add (je_m0202.mul je_m0202)).add (je_m0212.mul je_m0212)).add (je_m1201.mul je_m1201)).add (je_m1202.mul je_m1202)).add (je_m1212.mul je_m1212))).congr
    (fun ε w => by simp only [min2]; ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_det : JE (fun ε w => det (FF ε w))
    (fun w => (6))
    (fun w => (1) * (fb w) + (3) * (fa w))
    (fun w => (-214796 / 5235) * (fd w) + (-275698931 / 365446350) * (fc w) + (2) * (fa w * fb w))
    (fun w => (-197039 / 767800) * (fb w * fd w) + (232365857 / 730892700) * (fb w * fc w)
       + (92736889 / 2303400) * (fa w * fd w) + (-275698931 / 730892700) * (fa w * fc w))
    (fun w => (54279642532487 / 4208845612950) * (fc w * fd w)) := by
  refine (((je_F00.mul je_m1212).add ((JE.const (-1)).mul (je_F01.mul je_m1202))).add (je_F02.mul je_m1201)).congr
    (fun ε w => by rw [det_fin_three]; ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_det2 : JE (fun ε w => det (FF ε w) * det (FF ε w))
    (fun w => (36))
    (fun w => (12) * (fb w) + (36) * (fa w))
    (fun w => (-859184 / 1745) * (fd w) + (-551397862 / 60907725) * (fc w) + (1) * (fb w * fb w)
       + (30) * (fa w * fb w) + (9) * (fa w * fa w))
    (fun w => (-49028471 / 575850) * (fb w * fd w) + (84279728 / 36544635) * (fb w * fc w)
       + (45481769 / 191950) * (fa w * fd w) + (-551397862 / 60907725) * (fa w * fc w)
       + (4) * (fa w * fb w * fb w) + (12) * (fa w * fa w * fb w))
    (fun w => (46137321616 / 27405225) * (fd w * fd w)
       + (2279798579388446 / 10522114032375) * (fc w * fd w)
       + (76009900554542761 / 133551034728322500) * (fc w * fc w)
       + (-197039 / 383900) * (fb w * fb w * fd w)
       + (232365857 / 365446350) * (fb w * fb w * fc w)
       + (-49028471 / 575850) * (fa w * fb w * fd w)
       + (-340698542 / 182723175) * (fa w * fb w * fc w)
       + (92736889 / 383900) * (fa w * fa w * fd w)
       + (-275698931 / 121815450) * (fa w * fa w * fc w) + (4) * (fa w * fa w * fb w * fb w)) := by
  refine (je_det.mul je_det).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

/-- Approximation of the signed singular value number 0 up to `O(ε⁵)`. -/
noncomputable def X0 (ε : ℝ) (w : ℝ × ℝ) : ℝ :=
  ((1)) + ε * ((1) * (fa w)) + ε ^ 2 * ((-10570 / 1047) * (fd w) + (1770827 / 12181545) * (fc w) + (1 / 3) * (fa w * fa w))
    + ε ^ 3 * ((149 / 6600) * (fa w * fd w) + (148888339 / 730892700) * (fa w * fc w)
       + (-1 / 9) * (fa w * fa w * fb w))
    + ε ^ 4 * ((261609607911197 / 10611303120000) * (fd w * fd w)
       + (-40399046107297 / 1683538245180000) * (fc w * fd w)
       + (21536259292306597 / 1068408277826580000) * (fc w * fc w)
       + (321559 / 6910200) * (fa w * fb w * fd w)
       + (-41738759 / 2192678100) * (fa w * fb w * fc w)
       + (10570 / 9423) * (fa w * fa w * fd w) + (6705221 / 121815450) * (fa w * fa w * fc w)
       + (-1 / 54) * (fa w * fa w * fb w * fb w) + (-1 / 27) * (fa w * fa w * fa w * fa w))

theorem je_X0 : JE X0 (fun w => (1)) (fun w => (1) * (fa w)) (fun w => (-10570 / 1047) * (fd w) + (1770827 / 12181545) * (fc w) + (1 / 3) * (fa w * fa w))
    (fun w => (149 / 6600) * (fa w * fd w) + (148888339 / 730892700) * (fa w * fc w)
       + (-1 / 9) * (fa w * fa w * fb w))
    (fun w => (261609607911197 / 10611303120000) * (fd w * fd w)
       + (-40399046107297 / 1683538245180000) * (fc w * fd w)
       + (21536259292306597 / 1068408277826580000) * (fc w * fc w)
       + (321559 / 6910200) * (fa w * fb w * fd w)
       + (-41738759 / 2192678100) * (fa w * fb w * fc w)
       + (10570 / 9423) * (fa w * fa w * fd w) + (6705221 / 121815450) * (fa w * fa w * fc w)
       + (-1 / 54) * (fa w * fa w * fb w * fb w) + (-1 / 27) * (fa w * fa w * fa w * fa w)) :=
  JE.poly4 (Bd.const (1)) ((Bd.const (1)).mul bd_fa) ((((Bd.const (-10570 / 1047)).mul bd_fd).add ((Bd.const (1770827 / 12181545)).mul bd_fc)).add ((Bd.const (1 / 3)).mul (bd_fa.mul bd_fa)))
    ((((Bd.const (149 / 6600)).mul (bd_fa.mul bd_fd)).add ((Bd.const (148888339 / 730892700)).mul (bd_fa.mul bd_fc))).add ((Bd.const (-1 / 9)).mul ((bd_fa.mul bd_fa).mul bd_fb)))
    ((((((((((Bd.const (261609607911197 / 10611303120000)).mul (bd_fd.mul bd_fd)).add ((Bd.const (-40399046107297 / 1683538245180000)).mul (bd_fc.mul bd_fd))).add ((Bd.const (21536259292306597 / 1068408277826580000)).mul (bd_fc.mul bd_fc))).add ((Bd.const (321559 / 6910200)).mul ((bd_fa.mul bd_fb).mul bd_fd))).add ((Bd.const (-41738759 / 2192678100)).mul ((bd_fa.mul bd_fb).mul bd_fc))).add ((Bd.const (10570 / 9423)).mul ((bd_fa.mul bd_fa).mul bd_fd))).add ((Bd.const (6705221 / 121815450)).mul ((bd_fa.mul bd_fa).mul bd_fc))).add ((Bd.const (-1 / 54)).mul (((bd_fa.mul bd_fa).mul bd_fb).mul bd_fb))).add ((Bd.const (-1 / 27)).mul (((bd_fa.mul bd_fa).mul bd_fa).mul bd_fa)))

/-- Approximation of the signed singular value number 1 up to `O(ε⁵)`. -/
noncomputable def X1 (ε : ℝ) (w : ℝ × ℝ) : ℝ :=
  ((2)) + ε * ((1) * (fb w) + (-1) * (fa w)) + ε ^ 2 * ((-78055259 / 121815450) * (fc w) + (1 / 5) * (fb w * fb w) + (1 / 3) * (fa w * fa w))
    + ε ^ 3 * ((149 / 11000) * (fb w * fd w) + (-450264857 / 3654463500) * (fb w * fc w)
       + (149 / 6600) * (fa w * fd w) + (148888339 / 730892700) * (fa w * fc w)
       + (1 / 25) * (fa w * fb w * fb w) + (-1 / 9) * (fa w * fa w * fb w))
    + ε ^ 4 * ((22201 / 36300000) * (fd w * fd w) + (1147400128 / 251244365625) * (fc w * fd w)
       + (66996208778415883 / 1335510347283225000) * (fc w * fc w)
       + (-51152 / 130875) * (fb w * fb w * fd w)
       + (180141007 / 9136158750) * (fb w * fb w * fc w)
       + (-1 / 125) * (fb w * fb w * fb w * fb w) + (362948 / 21594375) * (fa w * fb w * fd w)
       + (-2000753623 / 27408476250) * (fa w * fb w * fc w)
       + (10570 / 9423) * (fa w * fa w * fd w) + (6705221 / 121815450) * (fa w * fa w * fc w)
       + (32 / 3375) * (fa w * fa w * fb w * fb w) + (-1 / 27) * (fa w * fa w * fa w * fa w))

theorem je_X1 : JE X1 (fun w => (2)) (fun w => (1) * (fb w) + (-1) * (fa w)) (fun w => (-78055259 / 121815450) * (fc w) + (1 / 5) * (fb w * fb w) + (1 / 3) * (fa w * fa w))
    (fun w => (149 / 11000) * (fb w * fd w) + (-450264857 / 3654463500) * (fb w * fc w)
       + (149 / 6600) * (fa w * fd w) + (148888339 / 730892700) * (fa w * fc w)
       + (1 / 25) * (fa w * fb w * fb w) + (-1 / 9) * (fa w * fa w * fb w))
    (fun w => (22201 / 36300000) * (fd w * fd w) + (1147400128 / 251244365625) * (fc w * fd w)
       + (66996208778415883 / 1335510347283225000) * (fc w * fc w)
       + (-51152 / 130875) * (fb w * fb w * fd w)
       + (180141007 / 9136158750) * (fb w * fb w * fc w)
       + (-1 / 125) * (fb w * fb w * fb w * fb w) + (362948 / 21594375) * (fa w * fb w * fd w)
       + (-2000753623 / 27408476250) * (fa w * fb w * fc w)
       + (10570 / 9423) * (fa w * fa w * fd w) + (6705221 / 121815450) * (fa w * fa w * fc w)
       + (32 / 3375) * (fa w * fa w * fb w * fb w) + (-1 / 27) * (fa w * fa w * fa w * fa w)) :=
  JE.poly4 (Bd.const (2)) (((Bd.const (1)).mul bd_fb).add ((Bd.const (-1)).mul bd_fa)) ((((Bd.const (-78055259 / 121815450)).mul bd_fc).add ((Bd.const (1 / 5)).mul (bd_fb.mul bd_fb))).add ((Bd.const (1 / 3)).mul (bd_fa.mul bd_fa)))
    (((((((Bd.const (149 / 11000)).mul (bd_fb.mul bd_fd)).add ((Bd.const (-450264857 / 3654463500)).mul (bd_fb.mul bd_fc))).add ((Bd.const (149 / 6600)).mul (bd_fa.mul bd_fd))).add ((Bd.const (148888339 / 730892700)).mul (bd_fa.mul bd_fc))).add ((Bd.const (1 / 25)).mul ((bd_fa.mul bd_fb).mul bd_fb))).add ((Bd.const (-1 / 9)).mul ((bd_fa.mul bd_fa).mul bd_fb)))
    (((((((((((((Bd.const (22201 / 36300000)).mul (bd_fd.mul bd_fd)).add ((Bd.const (1147400128 / 251244365625)).mul (bd_fc.mul bd_fd))).add ((Bd.const (66996208778415883 / 1335510347283225000)).mul (bd_fc.mul bd_fc))).add ((Bd.const (-51152 / 130875)).mul ((bd_fb.mul bd_fb).mul bd_fd))).add ((Bd.const (180141007 / 9136158750)).mul ((bd_fb.mul bd_fb).mul bd_fc))).add ((Bd.const (-1 / 125)).mul (((bd_fb.mul bd_fb).mul bd_fb).mul bd_fb))).add ((Bd.const (362948 / 21594375)).mul ((bd_fa.mul bd_fb).mul bd_fd))).add ((Bd.const (-2000753623 / 27408476250)).mul ((bd_fa.mul bd_fb).mul bd_fc))).add ((Bd.const (10570 / 9423)).mul ((bd_fa.mul bd_fa).mul bd_fd))).add ((Bd.const (6705221 / 121815450)).mul ((bd_fa.mul bd_fa).mul bd_fc))).add ((Bd.const (32 / 3375)).mul (((bd_fa.mul bd_fa).mul bd_fb).mul bd_fb))).add ((Bd.const (-1 / 27)).mul (((bd_fa.mul bd_fa).mul bd_fa).mul bd_fa)))

/-- Approximation of the signed singular value number 2 up to `O(ε⁵)`. -/
noncomputable def X2 (ε : ℝ) (w : ℝ × ℝ) : ℝ :=
  ((3)) + ε * ((-1) * (fb w)) + ε ^ 2 * ((51152 / 5235) * (fd w) + (5402477 / 36544635) * (fc w) + (1 / 5) * (fb w * fb w))
    + ε ^ 3 * ((149 / 11000) * (fb w * fd w) + (-450264857 / 3654463500) * (fb w * fc w)
       + (1 / 25) * (fa w * fb w * fb w))
    + ε ^ 4 * ((1309557082660027 / 53056515600000) * (fd w * fd w)
       + (106487801994487 / 8417691225900000) * (fc w * fd w)
       + (5910830439508361 / 197853384782700000) * (fc w * fc w)
       + (-51152 / 130875) * (fb w * fb w * fd w)
       + (180141007 / 9136158750) * (fb w * fb w * fc w)
       + (-1 / 125) * (fb w * fb w * fb w * fb w)
       + (-570599 / 19195000) * (fa w * fb w * fd w)
       + (-36518991 / 676752500) * (fa w * fb w * fc w)
       + (7 / 250) * (fa w * fa w * fb w * fb w))

theorem je_X2 : JE X2 (fun w => (3)) (fun w => (-1) * (fb w)) (fun w => (51152 / 5235) * (fd w) + (5402477 / 36544635) * (fc w) + (1 / 5) * (fb w * fb w))
    (fun w => (149 / 11000) * (fb w * fd w) + (-450264857 / 3654463500) * (fb w * fc w)
       + (1 / 25) * (fa w * fb w * fb w))
    (fun w => (1309557082660027 / 53056515600000) * (fd w * fd w)
       + (106487801994487 / 8417691225900000) * (fc w * fd w)
       + (5910830439508361 / 197853384782700000) * (fc w * fc w)
       + (-51152 / 130875) * (fb w * fb w * fd w)
       + (180141007 / 9136158750) * (fb w * fb w * fc w)
       + (-1 / 125) * (fb w * fb w * fb w * fb w)
       + (-570599 / 19195000) * (fa w * fb w * fd w)
       + (-36518991 / 676752500) * (fa w * fb w * fc w)
       + (7 / 250) * (fa w * fa w * fb w * fb w)) :=
  JE.poly4 (Bd.const (3)) ((Bd.const (-1)).mul bd_fb) ((((Bd.const (51152 / 5235)).mul bd_fd).add ((Bd.const (5402477 / 36544635)).mul bd_fc)).add ((Bd.const (1 / 5)).mul (bd_fb.mul bd_fb)))
    ((((Bd.const (149 / 11000)).mul (bd_fb.mul bd_fd)).add ((Bd.const (-450264857 / 3654463500)).mul (bd_fb.mul bd_fc))).add ((Bd.const (1 / 25)).mul ((bd_fa.mul bd_fb).mul bd_fb)))
    ((((((((((Bd.const (1309557082660027 / 53056515600000)).mul (bd_fd.mul bd_fd)).add ((Bd.const (106487801994487 / 8417691225900000)).mul (bd_fc.mul bd_fd))).add ((Bd.const (5910830439508361 / 197853384782700000)).mul (bd_fc.mul bd_fc))).add ((Bd.const (-51152 / 130875)).mul ((bd_fb.mul bd_fb).mul bd_fd))).add ((Bd.const (180141007 / 9136158750)).mul ((bd_fb.mul bd_fb).mul bd_fc))).add ((Bd.const (-1 / 125)).mul (((bd_fb.mul bd_fb).mul bd_fb).mul bd_fb))).add ((Bd.const (-570599 / 19195000)).mul ((bd_fa.mul bd_fb).mul bd_fd))).add ((Bd.const (-36518991 / 676752500)).mul ((bd_fa.mul bd_fb).mul bd_fc))).add ((Bd.const (7 / 250)).mul (((bd_fa.mul bd_fa).mul bd_fb).mul bd_fb)))

end Morrey
