import Mathlib
import Compressible.ExpA

/-! # Residual of the approximate root 1

Generated file; every identity is checked by Lean. -/

open Matrix

namespace Morrey


theorem je_Y1 : JE (fun ε w => X1 ε w * X1 ε w)
    (fun w => (4))
    (fun w => (4) * (fb w) + (-4) * (fa w))
    (fun w => (-156110518 / 60907725) * (fc w) + (9 / 5) * (fb w * fb w) + (-2) * (fa w * fb w)
       + (7 / 3) * (fa w * fa w))
    (fun w => (149 / 2750) * (fb w * fd w) + (-1621093742 / 913615875) * (fb w * fc w)
       + (2 / 5) * (fb w * fb w * fb w) + (149 / 1650) * (fa w * fd w)
       + (383054116 / 182723175) * (fa w * fc w) + (-6 / 25) * (fa w * fb w * fb w)
       + (2 / 9) * (fa w * fa w * fb w) + (-2 / 3) * (fa w * fa w * fa w))
    (fun w => (22201 / 9075000) * (fd w * fd w) + (4589600512 / 251244365625) * (fc w * fd w)
       + (408160473146900411 / 667755173641612500) * (fc w * fc w)
       + (-8846749 / 5758500) * (fb w * fb w * fd w)
       + (-1290806009 / 3045386250) * (fb w * fb w * fc w)
       + (1 / 125) * (fb w * fb w * fb w * fb w) + (3683599 / 43188750) * (fa w * fb w * fd w)
       + (4958791894 / 13704238125) * (fa w * fb w * fc w)
       + (2 / 25) * (fa w * fb w * fb w * fb w) + (46039991 / 10365300) * (fa w * fa w * fd w)
       + (-44907241 / 73089270) * (fa w * fa w * fc w)
       + (-442 / 3375) * (fa w * fa w * fb w * fb w) + (2 / 9) * (fa w * fa w * fa w * fb w)
       + (-1 / 27) * (fa w * fa w * fa w * fa w)) := by
  refine (je_X1.mul je_X1).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_Z1 : JE (fun ε w => X1 ε w * X1 ε w - frobSq (FF ε w))
    (fun w => (-10))
    (fun w => (6) * (fb w) + (-2) * (fa w))
    (fun w => (-201212 / 5235) * (fd w) + (-14346608 / 12181545) * (fc w) + (-11 / 5) * (fb w * fb w)
       + (-5 / 3) * (fa w * fa w))
    (fun w => (112066391 / 5758500) * (fb w * fd w) + (1891042271 / 1827231750) * (fb w * fc w)
       + (2 / 5) * (fb w * fb w * fb w) + (23201999 / 1151700) * (fa w * fd w)
       + (-255137959 / 365446350) * (fa w * fc w) + (-6 / 25) * (fa w * fb w * fb w)
       + (2 / 9) * (fa w * fa w * fb w) + (-2 / 3) * (fa w * fa w * fa w))
    (fun w => (-476057277464003 / 1205829900000) * (fd w * fd w)
       + (4589600512 / 251244365625) * (fc w * fd w)
       + (-350638493141745113 / 1335510347283225000) * (fc w * fc w)
       + (-8846749 / 5758500) * (fb w * fb w * fd w)
       + (-1290806009 / 3045386250) * (fb w * fb w * fc w)
       + (1 / 125) * (fb w * fb w * fb w * fb w) + (3683599 / 43188750) * (fa w * fb w * fd w)
       + (4958791894 / 13704238125) * (fa w * fb w * fc w)
       + (2 / 25) * (fa w * fb w * fb w * fb w) + (46039991 / 10365300) * (fa w * fa w * fd w)
       + (-44907241 / 73089270) * (fa w * fa w * fc w)
       + (-442 / 3375) * (fa w * fa w * fb w * fb w) + (2 / 9) * (fa w * fa w * fa w * fb w)
       + (-1 / 27) * (fa w * fa w * fa w * fa w)) := by
  refine (je_Y1.add ((JE.const (-1)).mul je_frob)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_V1 : JE (fun ε w => (X1 ε w * X1 ε w - frobSq (FF ε w)) * (X1 ε w * X1 ε w) + min2 (FF ε w))
    (fun w => (9))
    (fun w => (-6) * (fb w) + (18) * (fa w))
    (fun w => (-214796 / 1745) * (fd w) + (8535968 / 2436309) * (fc w) + (11 / 5) * (fb w * fb w)
       + (-12) * (fa w * fb w) + (15) * (fa w * fa w))
    (fun w => (585553609 / 5758500) * (fb w * fd w) + (-5078530871 / 1827231750) * (fb w * fc w)
       + (-2 / 5) * (fb w * fb w * fb w) + (-24592237 / 383900) * (fa w * fd w)
       + (981512957 / 121815450) * (fa w * fc w) + (116 / 25) * (fa w * fb w * fb w)
       + (-12) * (fa w * fa w * fb w) + (6) * (fa w * fa w * fa w))
    (fun w => (5582542904727973 / 13264128900000) * (fd w * fd w)
       + (-13019886255562613 / 526105701618750) * (fc w * fd w)
       + (1351549990976009053 / 1335510347283225000) * (fc w * fc w)
       + (-246947251 / 5758500) * (fb w * fb w * fd w)
       + (359857301 / 338376250) * (fb w * fb w * fc w)
       + (-1 / 125) * (fb w * fb w * fb w * fb w)
       + (1189308737 / 14396250) * (fa w * fb w * fd w)
       + (-31634780878 / 4568079375) * (fa w * fb w * fc w)
       + (-22 / 25) * (fa w * fb w * fb w * fb w) + (22164803 / 383900) * (fa w * fa w * fd w)
       + (512214709 / 73089270) * (fa w * fa w * fc w)
       + (1993 / 375) * (fa w * fa w * fb w * fb w) + (-6) * (fa w * fa w * fa w * fb w)
       + (1 / 3) * (fa w * fa w * fa w * fa w)) := by
  refine ((je_Z1.mul je_Y1).add je_min2).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_res1 : JE (fun ε w => X1 ε w ^ 2 * X1 ε w ^ 2 * X1 ε w ^ 2 + -1 * (frobSq (FF ε w) * (X1 ε w ^ 2 * X1 ε w ^ 2))
      + min2 (FF ε w) * X1 ε w ^ 2 + -1 * (det (FF ε w) * det (FF ε w)))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0) := by
  refine ((je_V1.mul je_Y1).add ((JE.const (-1)).mul je_det2)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

end Morrey
