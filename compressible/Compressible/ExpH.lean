import Mathlib
import Compressible.ExpA
import Compressible.HPoly

/-! # Expansion of `h` along the approximate singular values, and its Fourier form

Generated file; every identity is checked by Lean. -/

open Matrix

namespace Morrey


theorem je_d01 : JE (fun ε w => X0 ε w - 1)
    (fun w => 0)
    (fun w => (1) * (fa w))
    (fun w => (-10570 / 1047) * (fd w) + (1770827 / 12181545) * (fc w) + (1 / 3) * (fa w * fa w))
    (fun w => (149 / 6600) * (fa w * fd w) + (148888339 / 730892700) * (fa w * fc w)
       + (-1 / 9) * (fa w * fa w * fb w))
    (fun w => (261609607911197 / 10611303120000) * (fd w * fd w)
       + (-40399046107297 / 1683538245180000) * (fc w * fd w)
       + (21536259292306597 / 1068408277826580000) * (fc w * fc w)
       + (321559 / 6910200) * (fa w * fb w * fd w)
       + (-41738759 / 2192678100) * (fa w * fb w * fc w)
       + (10570 / 9423) * (fa w * fa w * fd w) + (6705221 / 121815450) * (fa w * fa w * fc w)
       + (-1 / 54) * (fa w * fa w * fb w * fb w) + (-1 / 27) * (fa w * fa w * fa w * fa w)) := by
  refine (je_X0.add (JE.const (-1))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d02 : JE (fun ε w => (X0 ε w - 1) ^ 2)
    (fun w => 0)
    (fun w => 0)
    (fun w => (1) * (fa w * fa w))
    (fun w => (-21140 / 1047) * (fa w * fd w) + (3541654 / 12181545) * (fa w * fc w)
       + (2 / 3) * (fa w * fa w * fa w))
    (fun w => (111724900 / 1096209) * (fd w * fd w) + (-7487056556 / 2550815523) * (fc w * fd w)
       + (3135828263929 / 148390038587025) * (fc w * fc w)
       + (-23097997 / 3455100) * (fa w * fa w * fd w)
       + (184304879 / 365446350) * (fa w * fa w * fc w)
       + (-2 / 9) * (fa w * fa w * fa w * fb w) + (1 / 9) * (fa w * fa w * fa w * fa w)) := by
  refine (je_d01.mul je_d01).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d03 : JE (fun ε w => (X0 ε w - 1) ^ 3)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (1) * (fa w * fa w * fa w))
    (fun w => (-10570 / 349) * (fa w * fa w * fd w) + (1770827 / 4060515) * (fa w * fa w * fc w)
       + (1) * (fa w * fa w * fa w * fa w)) := by
  refine (je_d02.mul je_d01).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d04 : JE (fun ε w => (X0 ε w - 1) ^ 4)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (1) * (fa w * fa w * fa w * fa w)) := by
  refine (je_d03.mul je_d01).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d11 : JE (fun ε w => X1 ε w - 2)
    (fun w => 0)
    (fun w => (1) * (fb w) + (-1) * (fa w))
    (fun w => (-78055259 / 121815450) * (fc w) + (1 / 5) * (fb w * fb w) + (1 / 3) * (fa w * fa w))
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
       + (32 / 3375) * (fa w * fa w * fb w * fb w) + (-1 / 27) * (fa w * fa w * fa w * fa w)) := by
  refine (je_X1.add (JE.const (-2))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d12 : JE (fun ε w => (X1 ε w - 2) ^ 2)
    (fun w => 0)
    (fun w => 0)
    (fun w => (1) * (fb w * fb w) + (-2) * (fa w * fb w) + (1) * (fa w * fa w))
    (fun w => (-78055259 / 60907725) * (fb w * fc w) + (2 / 5) * (fb w * fb w * fb w)
       + (78055259 / 60907725) * (fa w * fc w) + (-2 / 5) * (fa w * fb w * fb w)
       + (2 / 3) * (fa w * fa w * fb w) + (-2 / 3) * (fa w * fa w * fa w))
    (fun w => (6092623457557081 / 14839003858702500) * (fc w * fc w)
       + (149 / 5500) * (fb w * fb w * fd w)
       + (-918596411 / 1827231750) * (fb w * fb w * fc w)
       + (1 / 25) * (fb w * fb w * fb w * fb w) + (149 / 8250) * (fa w * fb w * fd w)
       + (597353276 / 913615875) * (fa w * fb w * fc w)
       + (2 / 25) * (fa w * fb w * fb w * fb w) + (-149 / 3300) * (fa w * fa w * fd w)
       + (-304998857 / 365446350) * (fa w * fa w * fc w)
       + (-38 / 225) * (fa w * fa w * fb w * fb w) + (2 / 9) * (fa w * fa w * fa w * fb w)
       + (1 / 9) * (fa w * fa w * fa w * fa w)) := by
  refine (je_d11.mul je_d11).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d13 : JE (fun ε w => (X1 ε w - 2) ^ 3)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (1) * (fb w * fb w * fb w) + (-3) * (fa w * fb w * fb w) + (3) * (fa w * fa w * fb w)
       + (-1) * (fa w * fa w * fa w))
    (fun w => (-78055259 / 40605150) * (fb w * fb w * fc w) + (3 / 5) * (fb w * fb w * fb w * fb w)
       + (78055259 / 20302575) * (fa w * fb w * fc w) + (-6 / 5) * (fa w * fb w * fb w * fb w)
       + (-78055259 / 40605150) * (fa w * fa w * fc w) + (8 / 5) * (fa w * fa w * fb w * fb w)
       + (-2) * (fa w * fa w * fa w * fb w) + (1) * (fa w * fa w * fa w * fa w)) := by
  refine (je_d12.mul je_d11).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d14 : JE (fun ε w => (X1 ε w - 2) ^ 4)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (1) * (fb w * fb w * fb w * fb w) + (-4) * (fa w * fb w * fb w * fb w)
       + (6) * (fa w * fa w * fb w * fb w) + (-4) * (fa w * fa w * fa w * fb w)
       + (1) * (fa w * fa w * fa w * fa w)) := by
  refine (je_d13.mul je_d11).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d21 : JE (fun ε w => X2 ε w - 3)
    (fun w => 0)
    (fun w => (-1) * (fb w))
    (fun w => (51152 / 5235) * (fd w) + (5402477 / 36544635) * (fc w) + (1 / 5) * (fb w * fb w))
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
       + (7 / 250) * (fa w * fa w * fb w * fb w)) := by
  refine (je_X2.add (JE.const (-3))).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d22 : JE (fun ε w => (X2 ε w - 3) ^ 2)
    (fun w => 0)
    (fun w => 0)
    (fun w => (1) * (fb w * fb w))
    (fun w => (-102304 / 5235) * (fb w * fd w) + (-10804954 / 36544635) * (fb w * fc w)
       + (-2 / 5) * (fb w * fb w * fb w))
    (fun w => (2616527104 / 27405225) * (fd w * fd w) + (552695007008 / 191311164225) * (fc w * fd w)
       + (29186757735529 / 1335510347283225) * (fc w * fc w)
       + (22350877 / 5758500) * (fb w * fb w * fd w)
       + (20678311 / 67675250) * (fb w * fb w * fc w) + (1 / 25) * (fb w * fb w * fb w * fb w)
       + (-2 / 25) * (fa w * fb w * fb w * fb w)) := by
  refine (je_d21.mul je_d21).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d23 : JE (fun ε w => (X2 ε w - 3) ^ 3)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-1) * (fb w * fb w * fb w))
    (fun w => (51152 / 1745) * (fb w * fb w * fd w) + (5402477 / 12181545) * (fb w * fb w * fc w)
       + (3 / 5) * (fb w * fb w * fb w * fb w)) := by
  refine (je_d22.mul je_d21).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_d24 : JE (fun ε w => (X2 ε w - 3) ^ 4)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (1) * (fb w * fb w * fb w * fb w)) := by
  refine (je_d23.mul je_d21).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t0 : JE (fun ε w => (1) * ((X1 ε w - 2) ^ 1))
    (fun w => 0)
    (fun w => (1) * (fb w) + (-1) * (fa w))
    (fun w => (-78055259 / 121815450) * (fc w) + (1 / 5) * (fb w * fb w) + (1 / 3) * (fa w * fa w))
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
       + (32 / 3375) * (fa w * fa w * fb w * fb w) + (-1 / 27) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (1)).mul je_d11).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t1 : JE (fun ε w => (2) * ((X2 ε w - 3) ^ 1))
    (fun w => 0)
    (fun w => (-2) * (fb w))
    (fun w => (102304 / 5235) * (fd w) + (10804954 / 36544635) * (fc w) + (2 / 5) * (fb w * fb w))
    (fun w => (149 / 5500) * (fb w * fd w) + (-450264857 / 1827231750) * (fb w * fc w)
       + (2 / 25) * (fa w * fb w * fb w))
    (fun w => (1309557082660027 / 26528257800000) * (fd w * fd w)
       + (106487801994487 / 4208845612950000) * (fc w * fd w)
       + (5910830439508361 / 98926692391350000) * (fc w * fc w)
       + (-102304 / 130875) * (fb w * fb w * fd w)
       + (180141007 / 4568079375) * (fb w * fb w * fc w)
       + (-2 / 125) * (fb w * fb w * fb w * fb w) + (-570599 / 9597500) * (fa w * fb w * fd w)
       + (-36518991 / 338376250) * (fa w * fb w * fc w)
       + (7 / 125) * (fa w * fa w * fb w * fb w)) := by
  refine ((JE.const (2)).mul je_d21).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t2 : JE (fun ε w => (1 / 2) * ((X0 ε w - 1) ^ 2))
    (fun w => 0)
    (fun w => 0)
    (fun w => (1 / 2) * (fa w * fa w))
    (fun w => (-10570 / 1047) * (fa w * fd w) + (1770827 / 12181545) * (fa w * fc w)
       + (1 / 3) * (fa w * fa w * fa w))
    (fun w => (55862450 / 1096209) * (fd w * fd w) + (-3743528278 / 2550815523) * (fc w * fd w)
       + (3135828263929 / 296780077174050) * (fc w * fc w)
       + (-23097997 / 6910200) * (fa w * fa w * fd w)
       + (184304879 / 730892700) * (fa w * fa w * fc w)
       + (-1 / 9) * (fa w * fa w * fa w * fb w) + (1 / 18) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (1 / 2)).mul je_d02).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t3 : JE (fun ε w => (4 / 3) * ((X0 ε w - 1) ^ 1 * (X1 ε w - 2) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => (4 / 3) * (fa w * fb w) + (-4 / 3) * (fa w * fa w))
    (fun w => (-42280 / 3141) * (fb w * fd w) + (7083308 / 36544635) * (fb w * fc w)
       + (42280 / 3141) * (fa w * fd w) + (-191527058 / 182723175) * (fa w * fc w)
       + (4 / 15) * (fa w * fb w * fb w) + (4 / 9) * (fa w * fa w * fb w))
    (fun w => (330017635052 / 38262232845) * (fc w * fd w)
       + (-276444720258386 / 2225850578805375) * (fc w * fc w)
       + (-8456 / 3141) * (fb w * fb w * fd w) + (7083308 / 182723175) * (fb w * fb w * fc w)
       + (596 / 12375) * (fa w * fb w * fd w) + (98058946 / 913615875) * (fa w * fb w * fc w)
       + (-42280 / 9423) * (fa w * fa w * fd w)
       + (-13410442 / 60907725) * (fa w * fa w * fc w)
       + (-4 / 675) * (fa w * fa w * fb w * fb w) + (4 / 27) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (4 / 3)).mul (je_d01.mul je_d11)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t4 : JE (fun ε w => (149 / 100) * ((X0 ε w - 1) ^ 1 * (X2 ε w - 3) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => (-149 / 100) * (fa w * fb w))
    (fun w => (157493 / 10470) * (fb w * fd w) + (-263853223 / 1218154500) * (fb w * fc w)
       + (1905412 / 130875) * (fa w * fd w) + (804969073 / 3654463500) * (fa w * fc w)
       + (149 / 500) * (fa w * fb w * fb w) + (-149 / 300) * (fa w * fa w * fb w))
    (fun w => (-4028040968 / 27405225) * (fd w * fd w)
       + (-1026377659681 / 9565558211250) * (fc w * fd w)
       + (1425460968633371 / 44517011576107500) * (fc w * fc w)
       + (-157493 / 52350) * (fb w * fb w * fd w)
       + (263853223 / 6090772500) * (fb w * fb w * fc w)
       + (-22201 / 1650000) * (fa w * fb w * fd w)
       + (-22251409531 / 45680793750) * (fa w * fb w * fc w)
       + (1905412 / 392625) * (fa w * fa w * fd w)
       + (804969073 / 10963390500) * (fa w * fa w * fc w)
       + (7301 / 22500) * (fa w * fa w * fb w * fb w)) := by
  refine ((JE.const (149 / 100)).mul (je_d01.mul je_d21)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t5 : JE (fun ε w => (1 / 2) * ((X1 ε w - 2) ^ 2))
    (fun w => 0)
    (fun w => 0)
    (fun w => (1 / 2) * (fb w * fb w) + (-1) * (fa w * fb w) + (1 / 2) * (fa w * fa w))
    (fun w => (-78055259 / 121815450) * (fb w * fc w) + (1 / 5) * (fb w * fb w * fb w)
       + (78055259 / 121815450) * (fa w * fc w) + (-1 / 5) * (fa w * fb w * fb w)
       + (1 / 3) * (fa w * fa w * fb w) + (-1 / 3) * (fa w * fa w * fa w))
    (fun w => (6092623457557081 / 29678007717405000) * (fc w * fc w)
       + (149 / 11000) * (fb w * fb w * fd w)
       + (-918596411 / 3654463500) * (fb w * fb w * fc w)
       + (1 / 50) * (fb w * fb w * fb w * fb w) + (149 / 16500) * (fa w * fb w * fd w)
       + (298676638 / 913615875) * (fa w * fb w * fc w)
       + (1 / 25) * (fa w * fb w * fb w * fb w) + (-149 / 6600) * (fa w * fa w * fd w)
       + (-304998857 / 730892700) * (fa w * fa w * fc w)
       + (-19 / 225) * (fa w * fa w * fb w * fb w) + (1 / 9) * (fa w * fa w * fa w * fb w)
       + (1 / 18) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (1 / 2)).mul je_d12).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t6 : JE (fun ε w => (8 / 5) * ((X1 ε w - 2) ^ 1 * (X2 ε w - 3) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => (-8 / 5) * (fb w * fb w) + (8 / 5) * (fa w * fb w))
    (fun w => (409216 / 26175) * (fb w * fd w) + (1152762188 / 913615875) * (fb w * fc w)
       + (-409216 / 26175) * (fa w * fd w) + (-43219816 / 182723175) * (fa w * fc w)
       + (-8 / 25) * (fa w * fb w * fb w) + (-8 / 15) * (fa w * fa w * fb w))
    (fun w => (-15970730433472 / 1594259701875) * (fc w * fd w)
       + (-1686766965906172 / 11129252894026875) * (fc w * fc w)
       + (409216 / 130875) * (fb w * fb w * fd w)
       + (-720564028 / 4568079375) * (fb w * fb w * fc w)
       + (8 / 125) * (fb w * fb w * fb w * fb w) + (-1192 / 20625) * (fa w * fb w * fd w)
       + (-196117892 / 1522693125) * (fa w * fb w * fc w)
       + (409216 / 78525) * (fa w * fa w * fd w)
       + (43219816 / 548169525) * (fa w * fa w * fc w)
       + (248 / 1125) * (fa w * fa w * fb w * fb w)) := by
  refine ((JE.const (8 / 5)).mul (je_d11.mul je_d21)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t7 : JE (fun ε w => (1 / 2) * ((X2 ε w - 3) ^ 2))
    (fun w => 0)
    (fun w => 0)
    (fun w => (1 / 2) * (fb w * fb w))
    (fun w => (-51152 / 5235) * (fb w * fd w) + (-5402477 / 36544635) * (fb w * fc w)
       + (-1 / 5) * (fb w * fb w * fb w))
    (fun w => (1308263552 / 27405225) * (fd w * fd w) + (276347503504 / 191311164225) * (fc w * fd w)
       + (29186757735529 / 2671020694566450) * (fc w * fc w)
       + (22350877 / 11517000) * (fb w * fb w * fd w)
       + (20678311 / 135350500) * (fb w * fb w * fc w)
       + (1 / 50) * (fb w * fb w * fb w * fb w) + (-1 / 25) * (fa w * fb w * fb w * fb w)) := by
  refine ((JE.const (1 / 2)).mul je_d22).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t8 : JE (fun ε w => (-647 / 1500) * ((X0 ε w - 1) ^ 3))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-647 / 1500) * (fa w * fa w * fa w))
    (fun w => (683879 / 52350) * (fa w * fa w * fd w)
       + (-1145725069 / 6090772500) * (fa w * fa w * fc w)
       + (-647 / 1500) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (-647 / 1500)).mul je_d03).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t9 : JE (fun ε w => (-149 / 250) * ((X0 ε w - 1) ^ 2 * (X1 ε w - 2) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-149 / 250) * (fa w * fa w * fb w) + (149 / 250) * (fa w * fa w * fa w))
    (fun w => (314986 / 26175) * (fa w * fb w * fd w)
       + (-263853223 / 1522693125) * (fa w * fb w * fc w)
       + (-314986 / 26175) * (fa w * fa w * fd w)
       + (5635766017 / 10151287500) * (fa w * fa w * fc w)
       + (-149 / 1250) * (fa w * fa w * fb w * fb w)
       + (-149 / 375) * (fa w * fa w * fa w * fb w)
       + (149 / 750) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (-149 / 250)).mul (je_d02.mul je_d11)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t10 : JE (fun ε w => (-63 / 100) * ((X0 ε w - 1) ^ 2 * (X2 ε w - 3) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (63 / 100) * (fa w * fa w * fb w))
    (fun w => (-22197 / 1745) * (fa w * fb w * fd w) + (12395789 / 67675250) * (fa w * fb w * fc w)
       + (-268548 / 43625) * (fa w * fa w * fd w)
       + (-37817339 / 406051500) * (fa w * fa w * fc w)
       + (-63 / 500) * (fa w * fa w * fb w * fb w) + (21 / 50) * (fa w * fa w * fa w * fb w)) := by
  refine ((JE.const (-63 / 100)).mul (je_d02.mul je_d21)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t11 : JE (fun ε w => (-847 / 1500) * ((X0 ε w - 1) ^ 1 * (X1 ε w - 2) ^ 2))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-847 / 1500) * (fa w * fb w * fb w) + (847 / 750) * (fa w * fa w * fb w)
       + (-847 / 1500) * (fa w * fa w * fa w))
    (fun w => (895279 / 157050) * (fb w * fb w * fd w)
       + (-1499890469 / 18272317500) * (fb w * fb w * fc w)
       + (-895279 / 78525) * (fa w * fb w * fd w)
       + (81111709063 / 91361587500) * (fa w * fb w * fc w)
       + (-847 / 3750) * (fa w * fb w * fb w * fb w)
       + (895279 / 157050) * (fa w * fa w * fd w)
       + (-12268709453 / 15226931250) * (fa w * fa w * fc w)
       + (847 / 22500) * (fa w * fa w * fb w * fb w)
       + (847 / 4500) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (-847 / 1500)).mul (je_d01.mul je_d12)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t12 : JE (fun ε w => (-2 / 5) * ((X1 ε w - 2) ^ 3))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-2 / 5) * (fb w * fb w * fb w) + (6 / 5) * (fa w * fb w * fb w)
       + (-6 / 5) * (fa w * fa w * fb w) + (2 / 5) * (fa w * fa w * fa w))
    (fun w => (78055259 / 101512875) * (fb w * fb w * fc w) + (-6 / 25) * (fb w * fb w * fb w * fb w)
       + (-156110518 / 101512875) * (fa w * fb w * fc w)
       + (12 / 25) * (fa w * fb w * fb w * fb w)
       + (78055259 / 101512875) * (fa w * fa w * fc w)
       + (-16 / 25) * (fa w * fa w * fb w * fb w) + (4 / 5) * (fa w * fa w * fa w * fb w)
       + (-2 / 5) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (-2 / 5)).mul je_d13).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t13 : JE (fun ε w => (-2 / 5) * ((X1 ε w - 2) ^ 2 * (X2 ε w - 3) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (2 / 5) * (fb w * fb w * fb w) + (-4 / 5) * (fa w * fb w * fb w)
       + (2 / 5) * (fa w * fa w * fb w))
    (fun w => (-102304 / 26175) * (fb w * fb w * fd w)
       + (-522356324 / 913615875) * (fb w * fb w * fc w)
       + (2 / 25) * (fb w * fb w * fb w * fb w) + (204608 / 26175) * (fa w * fb w * fd w)
       + (576381094 / 913615875) * (fa w * fb w * fc w)
       + (-102304 / 26175) * (fa w * fa w * fd w)
       + (-10804954 / 182723175) * (fa w * fa w * fc w)
       + (14 / 75) * (fa w * fa w * fb w * fb w) + (-4 / 15) * (fa w * fa w * fa w * fb w)) := by
  refine ((JE.const (-2 / 5)).mul (je_d12.mul je_d21)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t14 : JE (fun ε w => (139655441 / 364500000) * ((X0 ε w - 1) ^ 4))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (139655441 / 364500000) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (139655441 / 364500000)).mul je_d04).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t15 : JE (fun ε w => (69729811 / 182250000) * ((X0 ε w - 1) ^ 3 * (X1 ε w - 2) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (69729811 / 182250000) * (fa w * fa w * fa w * fb w)
       + (-69729811 / 182250000) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (69729811 / 182250000)).mul (je_d03.mul je_d11)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t16 : JE (fun ε w => (-302557 / 9112500) * ((X0 ε w - 1) ^ 3 * (X2 ε w - 3) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (302557 / 9112500) * (fa w * fa w * fa w * fb w)) := by
  refine ((JE.const (-302557 / 9112500)).mul (je_d03.mul je_d21)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t17 : JE (fun ε w => (2032289 / 15187500) * ((X0 ε w - 1) ^ 2 * (X1 ε w - 2) ^ 2))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (2032289 / 15187500) * (fa w * fa w * fb w * fb w)
       + (-2032289 / 7593750) * (fa w * fa w * fa w * fb w)
       + (2032289 / 15187500) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (2032289 / 15187500)).mul (je_d02.mul je_d12)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t18 : JE (fun ε w => (-44097569 / 60750000) * ((X0 ε w - 1) ^ 2 * (X1 ε w - 2) ^ 1 * (X2 ε w - 3) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (44097569 / 60750000) * (fa w * fa w * fb w * fb w)
       + (-44097569 / 60750000) * (fa w * fa w * fa w * fb w)) := by
  refine ((JE.const (-44097569 / 60750000)).mul ((je_d02.mul je_d11).mul je_d21)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t19 : JE (fun ε w => (-32881703 / 121500000) * ((X0 ε w - 1) ^ 2 * (X2 ε w - 3) ^ 2))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-32881703 / 121500000) * (fa w * fa w * fb w * fb w)) := by
  refine ((JE.const (-32881703 / 121500000)).mul (je_d02.mul je_d22)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t20 : JE (fun ε w => (2006477 / 36450000) * ((X0 ε w - 1) ^ 1 * (X1 ε w - 2) ^ 3))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (2006477 / 36450000) * (fa w * fb w * fb w * fb w)
       + (-2006477 / 12150000) * (fa w * fa w * fb w * fb w)
       + (2006477 / 12150000) * (fa w * fa w * fa w * fb w)
       + (-2006477 / 36450000) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (2006477 / 36450000)).mul (je_d01.mul je_d13)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t21 : JE (fun ε w => (-2231618 / 3796875) * ((X0 ε w - 1) ^ 1 * (X1 ε w - 2) ^ 2 * (X2 ε w - 3) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (2231618 / 3796875) * (fa w * fb w * fb w * fb w)
       + (-4463236 / 3796875) * (fa w * fa w * fb w * fb w)
       + (2231618 / 3796875) * (fa w * fa w * fa w * fb w)) := by
  refine ((JE.const (-2231618 / 3796875)).mul ((je_d01.mul je_d12).mul je_d21)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t22 : JE (fun ε w => (-20777813 / 60750000) * ((X0 ε w - 1) ^ 1 * (X1 ε w - 2) ^ 1 * (X2 ε w - 3) ^ 2))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-20777813 / 60750000) * (fa w * fb w * fb w * fb w)
       + (20777813 / 60750000) * (fa w * fa w * fb w * fb w)) := by
  refine ((JE.const (-20777813 / 60750000)).mul ((je_d01.mul je_d11).mul je_d22)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t23 : JE (fun ε w => (352741 / 18225000) * ((X0 ε w - 1) ^ 1 * (X2 ε w - 3) ^ 3))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-352741 / 18225000) * (fa w * fb w * fb w * fb w)) := by
  refine ((JE.const (352741 / 18225000)).mul (je_d01.mul je_d23)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t24 : JE (fun ε w => (13456303 / 72900000) * ((X1 ε w - 2) ^ 4))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (13456303 / 72900000) * (fb w * fb w * fb w * fb w)
       + (-13456303 / 18225000) * (fa w * fb w * fb w * fb w)
       + (13456303 / 12150000) * (fa w * fa w * fb w * fb w)
       + (-13456303 / 18225000) * (fa w * fa w * fa w * fb w)
       + (13456303 / 72900000) * (fa w * fa w * fa w * fa w)) := by
  refine ((JE.const (13456303 / 72900000)).mul je_d14).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t25 : JE (fun ε w => (1303903 / 182250000) * ((X1 ε w - 2) ^ 3 * (X2 ε w - 3) ^ 1))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-1303903 / 182250000) * (fb w * fb w * fb w * fb w)
       + (1303903 / 60750000) * (fa w * fb w * fb w * fb w)
       + (-1303903 / 60750000) * (fa w * fa w * fb w * fb w)
       + (1303903 / 182250000) * (fa w * fa w * fa w * fb w)) := by
  refine ((JE.const (1303903 / 182250000)).mul (je_d13.mul je_d21)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t26 : JE (fun ε w => (1848719 / 15187500) * ((X1 ε w - 2) ^ 2 * (X2 ε w - 3) ^ 2))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (1848719 / 15187500) * (fb w * fb w * fb w * fb w)
       + (-1848719 / 7593750) * (fa w * fb w * fb w * fb w)
       + (1848719 / 15187500) * (fa w * fa w * fb w * fb w)) := by
  refine ((JE.const (1848719 / 15187500)).mul (je_d12.mul je_d22)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t27 : JE (fun ε w => (77415577 / 182250000) * ((X1 ε w - 2) ^ 1 * (X2 ε w - 3) ^ 3))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (-77415577 / 182250000) * (fb w * fb w * fb w * fb w)
       + (77415577 / 182250000) * (fa w * fb w * fb w * fb w)) := by
  refine ((JE.const (77415577 / 182250000)).mul (je_d11.mul je_d23)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_t28 : JE (fun ε w => (90135689 / 364500000) * ((X2 ε w - 3) ^ 4))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => (90135689 / 364500000) * (fb w * fb w * fb w * fb w)) := by
  refine ((JE.const (90135689 / 364500000)).mul je_d24).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

lemma four (X : ℝ) : Real.cos (4 * X) = 8 * Real.cos X ^ 4 - 8 * Real.cos X ^ 2 + 1 := by
  rw [show 4 * X = 2 * (2 * X) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring

lemma cos_0_1 (X Y : ℝ) : Real.cos (((0 : ℤ) : ℝ) * X + ((1 : ℤ) : ℝ) * Y) =
    (1) * Real.cos Y ^ 1 := by
  rw [show (((0 : ℤ) : ℝ) * X + ((1 : ℤ) : ℝ) * Y) = Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_0_2 (X Y : ℝ) : Real.cos (((0 : ℤ) : ℝ) * X + ((2 : ℤ) : ℝ) * Y) =
    (-1) + (2) * Real.cos Y ^ 2 := by
  rw [show (((0 : ℤ) : ℝ) * X + ((2 : ℤ) : ℝ) * Y) = 2 * Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_0_4 (X Y : ℝ) : Real.cos (((0 : ℤ) : ℝ) * X + ((4 : ℤ) : ℝ) * Y) =
    (1) + (-8) * Real.cos Y ^ 2 + (8) * Real.cos Y ^ 4 := by
  rw [show (((0 : ℤ) : ℝ) * X + ((4 : ℤ) : ℝ) * Y) = 4 * Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_1_m2 (X Y : ℝ) : Real.cos (((1 : ℤ) : ℝ) * X + ((-2 : ℤ) : ℝ) * Y) =
    (2) * Real.cos Y ^ 1 * (Real.sin X * Real.sin Y) ^ 1 + (-1) * Real.cos X ^ 1 + (2) * Real.cos X ^ 1 * Real.cos Y ^ 2 := by
  rw [show (((1 : ℤ) : ℝ) * X + ((-2 : ℤ) : ℝ) * Y) = X - 2 * Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_1_m1 (X Y : ℝ) : Real.cos (((1 : ℤ) : ℝ) * X + ((-1 : ℤ) : ℝ) * Y) =
    (1) * (Real.sin X * Real.sin Y) ^ 1 + (1) * Real.cos X ^ 1 * Real.cos Y ^ 1 := by
  rw [show (((1 : ℤ) : ℝ) * X + ((-1 : ℤ) : ℝ) * Y) = X - Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_1_0 (X Y : ℝ) : Real.cos (((1 : ℤ) : ℝ) * X + ((0 : ℤ) : ℝ) * Y) =
    (1) * Real.cos X ^ 1 := by
  rw [show (((1 : ℤ) : ℝ) * X + ((0 : ℤ) : ℝ) * Y) = X by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_1_1 (X Y : ℝ) : Real.cos (((1 : ℤ) : ℝ) * X + ((1 : ℤ) : ℝ) * Y) =
    (-1) * (Real.sin X * Real.sin Y) ^ 1 + (1) * Real.cos X ^ 1 * Real.cos Y ^ 1 := by
  rw [show (((1 : ℤ) : ℝ) * X + ((1 : ℤ) : ℝ) * Y) = X + Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_1_2 (X Y : ℝ) : Real.cos (((1 : ℤ) : ℝ) * X + ((2 : ℤ) : ℝ) * Y) =
    (-2) * Real.cos Y ^ 1 * (Real.sin X * Real.sin Y) ^ 1 + (-1) * Real.cos X ^ 1 + (2) * Real.cos X ^ 1 * Real.cos Y ^ 2 := by
  rw [show (((1 : ℤ) : ℝ) * X + ((2 : ℤ) : ℝ) * Y) = X + 2 * Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_2_m2 (X Y : ℝ) : Real.cos (((2 : ℤ) : ℝ) * X + ((-2 : ℤ) : ℝ) * Y) =
    (1) + (-2) * Real.cos Y ^ 2 + (4) * Real.cos X ^ 1 * Real.cos Y ^ 1 * (Real.sin X * Real.sin Y) ^ 1 + (-2) * Real.cos X ^ 2 + (4) * Real.cos X ^ 2 * Real.cos Y ^ 2 := by
  rw [show (((2 : ℤ) : ℝ) * X + ((-2 : ℤ) : ℝ) * Y) = 2 * X - 2 * Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_2_m1 (X Y : ℝ) : Real.cos (((2 : ℤ) : ℝ) * X + ((-1 : ℤ) : ℝ) * Y) =
    (-1) * Real.cos Y ^ 1 + (2) * Real.cos X ^ 1 * (Real.sin X * Real.sin Y) ^ 1 + (2) * Real.cos X ^ 2 * Real.cos Y ^ 1 := by
  rw [show (((2 : ℤ) : ℝ) * X + ((-1 : ℤ) : ℝ) * Y) = 2 * X - Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_2_0 (X Y : ℝ) : Real.cos (((2 : ℤ) : ℝ) * X + ((0 : ℤ) : ℝ) * Y) =
    (-1) + (2) * Real.cos X ^ 2 := by
  rw [show (((2 : ℤ) : ℝ) * X + ((0 : ℤ) : ℝ) * Y) = 2 * X by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_2_1 (X Y : ℝ) : Real.cos (((2 : ℤ) : ℝ) * X + ((1 : ℤ) : ℝ) * Y) =
    (-1) * Real.cos Y ^ 1 + (-2) * Real.cos X ^ 1 * (Real.sin X * Real.sin Y) ^ 1 + (2) * Real.cos X ^ 2 * Real.cos Y ^ 1 := by
  rw [show (((2 : ℤ) : ℝ) * X + ((1 : ℤ) : ℝ) * Y) = 2 * X + Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_2_2 (X Y : ℝ) : Real.cos (((2 : ℤ) : ℝ) * X + ((2 : ℤ) : ℝ) * Y) =
    (1) + (-2) * Real.cos Y ^ 2 + (-4) * Real.cos X ^ 1 * Real.cos Y ^ 1 * (Real.sin X * Real.sin Y) ^ 1 + (-2) * Real.cos X ^ 2 + (4) * Real.cos X ^ 2 * Real.cos Y ^ 2 := by
  rw [show (((2 : ℤ) : ℝ) * X + ((2 : ℤ) : ℝ) * Y) = 2 * X + 2 * Y by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

lemma cos_4_0 (X Y : ℝ) : Real.cos (((4 : ℤ) : ℝ) * X + ((0 : ℤ) : ℝ) * Y) =
    (1) + (-8) * Real.cos X ^ 2 + (8) * Real.cos X ^ 4 := by
  rw [show (((4 : ℤ) : ℝ) * X + ((0 : ℤ) : ℝ) * Y) = 4 * X by push_cast; ring]
  try simp only [Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, four]
  ring

noncomputable def LE1 : List (ℝ × ℤ × ℤ) := [((-1 : ℝ), 0, 1), ((-1 : ℝ), 1, 0)]
lemma LE1_ok : TPok LE1 := by simp [LE1, TPok]

theorem fourE1 (w : ℝ × ℝ) : (-1) * (fb w) + (-1) * (fa w)
    = (0) + TP LE1 w.1 w.2 := by
  have rel : (Real.sin w.1 * Real.sin w.2) ^ 2 = (1 - Real.cos w.1 ^ 2) * (1 - Real.cos w.2 ^ 2) := by
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
  simp only [LE1, TP, cos_0_1, cos_1_0]
  simp only [fa, fb, fc, fd, Real.cos_add, Real.cos_sub]
  linear_combination (0) * rel

noncomputable def LE2 : List (ℝ × ℤ × ℤ) := [((4138577 / 209400 : ℝ), 1, -1), ((-180435851 / 1461785400 : ℝ), 1, 1)]
lemma LE2_ok : TPok LE2 := by simp [LE2, TPok]

theorem fourE2 (w : ℝ × ℝ) : (102304 / 5235) * (fd w) + (-126116237 / 365446350) * (fc w)
       + (133 / 300) * (fa w * fb w)
    = (0) + TP LE2 w.1 w.2 := by
  have rel : (Real.sin w.1 * Real.sin w.2) ^ 2 = (1 - Real.cos w.1 ^ 2) * (1 - Real.cos w.2 ^ 2) := by
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
  simp only [LE2, TP, cos_1_m1, cos_1_1]
  simp only [fa, fb, fc, fd, Real.cos_add, Real.cos_sub]
  linear_combination (0) * rel

noncomputable def LE3 : List (ℝ × ℤ × ℤ) := [((20934980879471 / 18705980502000 : ℝ), 0, 1), ((258612847 / 69102000 : ℝ), 1, -2), ((212286199034117 / 56117941506000 : ℝ), 1, 0), ((147559921 / 3654463500 : ℝ), 1, 2), ((79913663 / 69102000 : ℝ), 2, -1), ((-45436807 / 1218154500 : ℝ), 2, 1)]
lemma LE3_ok : TPok LE3 := by simp [LE3, TPok]

theorem fourE3 (w : ℝ × ℝ) : (258612847 / 34551000) * (fb w * fd w) + (147559921 / 1827231750) * (fb w * fc w)
       + (79913663 / 34551000) * (fa w * fd w) + (-45436807 / 609077250) * (fa w * fc w)
    = (0) + TP LE3 w.1 w.2 := by
  have rel : (Real.sin w.1 * Real.sin w.2) ^ 2 = (1 - Real.cos w.1 ^ 2) * (1 - Real.cos w.2 ^ 2) := by
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
  simp only [LE3, TP, cos_0_1, cos_1_m2, cos_1_0, cos_1_2, cos_2_m1, cos_2_1]
  simp only [fa, fb, fc, fd, Real.cos_add, Real.cos_sub]
  linear_combination (0) * rel

noncomputable def LE4 : List (ℝ × ℤ × ℤ) := [((-97429555900975013 / 56117941506000000 : ℝ), 0, 2), ((1 / 192 : ℝ), 0, 4), ((-63402670831 / 138204000000 : ℝ), 2, -2), ((-97429555900975013 / 56117941506000000 : ℝ), 2, 0), ((3130431744629 / 87707124000000 : ℝ), 2, 2), ((1 / 192 : ℝ), 4, 0)]
lemma LE4_ok : TPok LE4 := by simp [LE4, TPok]

theorem fourE4 (w : ℝ × ℝ) : (7475920447 / 6910200000) * (fd w * fd w)
       + (-6283862191578977 / 4208845612950000) * (fc w * fd w)
       + (101916499387 / 1096339050000) * (fc w * fc w)
       + (1 / 24) * (fb w * fb w * fb w * fb w)
       + (-7475920447 / 1727550000) * (fa w * fb w * fd w)
       + (-101916499387 / 274084762500) * (fa w * fb w * fc w)
       + (328689 / 500000) * (fa w * fa w * fb w * fb w)
       + (1 / 24) * (fa w * fa w * fa w * fa w)
    = (-16491082008699631 / 42088456129500000) + TP LE4 w.1 w.2 := by
  have rel : (Real.sin w.1 * Real.sin w.2) ^ 2 = (1 - Real.cos w.1 ^ 2) * (1 - Real.cos w.2 ^ 2) := by
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
  simp only [LE4, TP, cos_0_2, cos_0_4, cos_2_m2, cos_2_0, cos_2_2, cos_4_0]
  simp only [fa, fb, fc, fd, Real.cos_add, Real.cos_sub]
  linear_combination ((44914130799212803 / 16835382451800000)) * rel

noncomputable def LJ1 : List (ℝ × ℤ × ℤ) := [((1 : ℝ), 0, 1), ((3 : ℝ), 1, 0)]
lemma LJ1_ok : TPok LJ1 := by simp [LJ1, TPok]

theorem fourJ1 (w : ℝ × ℝ) : (1) * (fb w) + (3) * (fa w)
    = (0) + TP LJ1 w.1 w.2 := by
  have rel : (Real.sin w.1 * Real.sin w.2) ^ 2 = (1 - Real.cos w.1 ^ 2) * (1 - Real.cos w.2 ^ 2) := by
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
  simp only [LJ1, TP, cos_0_1, cos_1_0]
  simp only [fa, fb, fc, fd, Real.cos_add, Real.cos_sub]
  linear_combination (0) * rel

noncomputable def LJ2 : List (ℝ × ℤ × ℤ) := [((-209561 / 5235 : ℝ), 1, -1), ((89747419 / 365446350 : ℝ), 1, 1)]
lemma LJ2_ok : TPok LJ2 := by simp [LJ2, TPok]

theorem fourJ2 (w : ℝ × ℝ) : (-214796 / 5235) * (fd w) + (-275698931 / 365446350) * (fc w) + (2) * (fa w * fb w)
    = (0) + TP LJ2 w.1 w.2 := by
  have rel : (Real.sin w.1 * Real.sin w.2) ^ 2 = (1 - Real.cos w.1 ^ 2) * (1 - Real.cos w.2 ^ 2) := by
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
  simp only [LJ2, TP, cos_1_m1, cos_1_1]
  simp only [fa, fb, fc, fd, Real.cos_add, Real.cos_sub]
  linear_combination (0) * rel

noncomputable def LJ3 : List (ℝ × ℤ × ℤ) := [((223818900910483 / 11223588301200 : ℝ), 0, 1), ((-197039 / 1535600 : ℝ), 1, -2), ((343961382893 / 11223588301200 : ℝ), 1, 0), ((232365857 / 1461785400 : ℝ), 1, 2), ((92736889 / 4606800 : ℝ), 2, -1), ((-275698931 / 1461785400 : ℝ), 2, 1)]
lemma LJ3_ok : TPok LJ3 := by simp [LJ3, TPok]

theorem fourJ3 (w : ℝ × ℝ) : (-197039 / 767800) * (fb w * fd w) + (232365857 / 730892700) * (fb w * fc w)
       + (92736889 / 2303400) * (fa w * fd w) + (-275698931 / 730892700) * (fa w * fc w)
    = (0) + TP LJ3 w.1 w.2 := by
  have rel : (Real.sin w.1 * Real.sin w.2) ^ 2 = (1 - Real.cos w.1 ^ 2) * (1 - Real.cos w.2 ^ 2) := by
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
  simp only [LJ3, TP, cos_0_1, cos_1_m2, cos_1_0, cos_1_2, cos_2_m1, cos_2_1]
  simp only [fa, fb, fc, fd, Real.cos_add, Real.cos_sub]
  linear_combination (0) * rel

noncomputable def LJ4 : List (ℝ × ℤ × ℤ) := [((54279642532487 / 8417691225900 : ℝ), 0, 2), ((54279642532487 / 8417691225900 : ℝ), 2, 0)]
lemma LJ4_ok : TPok LJ4 := by simp [LJ4, TPok]

theorem fourJ4 (w : ℝ × ℝ) : (54279642532487 / 4208845612950) * (fc w * fd w)
    = (0) + TP LJ4 w.1 w.2 := by
  have rel : (Real.sin w.1 * Real.sin w.2) ^ 2 = (1 - Real.cos w.1 ^ 2) * (1 - Real.cos w.2 ^ 2) := by
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
  simp only [LJ4, TP, cos_0_2, cos_2_0]
  simp only [fa, fb, fc, fd, Real.cos_add, Real.cos_sub]
  linear_combination ((-54279642532487 / 4208845612950)) * rel

theorem je_h : JE (fun ε w => h (X0 ε w - 1) (X1 ε w - 2) (X2 ε w - 3)) (fun _ => 0)
    (fun w => (0) + TP LE1 w.1 w.2)
    (fun w => (0) + TP LE2 w.1 w.2)
    (fun w => (0) + TP LE3 w.1 w.2)
    (fun w => (-16491082008699631 / 42088456129500000) + TP LE4 w.1 w.2) := by
  refine (((((((((((((((((((((((((((((je_t0.add je_t1).add je_t2).add je_t3).add je_t4).add je_t5).add je_t6).add je_t7).add je_t8).add je_t9).add je_t10).add je_t11).add je_t12).add je_t13).add je_t14).add je_t15).add je_t16).add je_t17).add je_t18).add je_t19).add je_t20).add je_t21).add je_t22).add je_t23).add je_t24).add je_t25).add je_t26).add je_t27).add je_t28)).congr (fun ε w => by simp only [h]; ring) (fun w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_)
  · rw [← fourE1 w]; ring
  · rw [← fourE2 w]; ring
  · rw [← fourE3 w]; ring
  · rw [← fourE4 w]; ring

theorem je_det' : JE (fun ε w => det (FF ε w)) (fun _ => 6)
    (fun w => (0) + TP LJ1 w.1 w.2)
    (fun w => (0) + TP LJ2 w.1 w.2)
    (fun w => (0) + TP LJ3 w.1 w.2)
    (fun w => (0) + TP LJ4 w.1 w.2) := by
  refine je_det.congr (fun ε w => rfl) (fun w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_)
  · rw [← fourJ1 w]
  · rw [← fourJ2 w]
  · rw [← fourJ3 w]
  · rw [← fourJ4 w]

end Morrey
