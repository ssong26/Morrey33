import Mathlib
import Compressible.ExpA

/-! # Residual of the approximate root 2

Generated file; every identity is checked by Lean. -/

open Matrix

namespace Morrey


theorem je_Y2 : JE (fun ε w => X2 ε w * X2 ε w)
    (fun w => (9))
    (fun w => (-6) * (fb w))
    (fun w => (102304 / 1745) * (fd w) + (10804954 / 12181545) * (fc w) + (11 / 5) * (fb w * fb w))
    (fun w => (-112066391 / 5758500) * (fb w * fd w) + (-1891042271 / 1827231750) * (fb w * fc w)
       + (-2 / 5) * (fb w * fb w * fb w) + (6 / 25) * (fa w * fb w * fb w))
    (fun w => (6461469484652081 / 26528257800000) * (fd w * fd w)
       + (12478753560159461 / 4208845612950000) * (fc w * fd w)
       + (537150781071235241 / 2671020694566450000) * (fc w * fc w)
       + (8846749 / 5758500) * (fb w * fb w * fd w)
       + (1290806009 / 3045386250) * (fb w * fb w * fc w)
       + (-1 / 125) * (fb w * fb w * fb w * fb w)
       + (-1711797 / 9597500) * (fa w * fb w * fd w)
       + (-109556973 / 338376250) * (fa w * fb w * fc w)
       + (-2 / 25) * (fa w * fb w * fb w * fb w) + (21 / 125) * (fa w * fa w * fb w * fb w)) := by
  refine (je_X2.mul je_X2).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_Z2 : JE (fun ε w => X2 ε w * X2 ε w - frobSq (FF ε w))
    (fun w => (-5))
    (fun w => (-4) * (fb w) + (2) * (fa w))
    (fun w => (21140 / 1047) * (fd w) + (138402248 / 60907725) * (fc w) + (-9 / 5) * (fb w * fb w)
       + (2) * (fa w * fb w) + (-4) * (fa w * fa w))
    (fun w => (-149 / 2750) * (fb w * fd w) + (1621093742 / 913615875) * (fb w * fc w)
       + (-2 / 5) * (fb w * fb w * fb w) + (23097997 / 1151700) * (fa w * fd w)
       + (-37823933 / 13535050) * (fa w * fc w) + (6 / 25) * (fa w * fb w * fb w))
    (fun w => (-1277254224149 / 8445800000) * (fd w * fd w)
       + (12478753560159461 / 4208845612950000) * (fc w * fd w)
       + (-1796768097799856629 / 2671020694566450000) * (fc w * fc w)
       + (8846749 / 5758500) * (fb w * fb w * fd w)
       + (1290806009 / 3045386250) * (fb w * fb w * fc w)
       + (-1 / 125) * (fb w * fb w * fb w * fb w)
       + (-1711797 / 9597500) * (fa w * fb w * fd w)
       + (-109556973 / 338376250) * (fa w * fb w * fc w)
       + (-2 / 25) * (fa w * fb w * fb w * fb w) + (21 / 125) * (fa w * fa w * fb w * fb w)) := by
  refine (je_Y2.add ((JE.const (-1)).mul je_frob)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_V2 : JE (fun ε w => (X2 ε w * X2 ε w - frobSq (FF ε w)) * (X2 ε w * X2 ε w) + min2 (FF ε w))
    (fun w => (4))
    (fun w => (4) * (fb w) + (4) * (fa w))
    (fun w => (-84560 / 1047) * (fd w) + (-85277438 / 60907725) * (fc w) + (9 / 5) * (fb w * fb w)
       + (6) * (fa w * fb w) + (1) * (fa w * fa w))
    (fun w => (-232383997 / 2879250) * (fb w * fd w) + (-558597542 / 913615875) * (fb w * fc w)
       + (2 / 5) * (fb w * fb w * fb w) + (149 / 550) * (fa w * fd w)
       + (-85277438 / 60907725) * (fa w * fc w) + (84 / 25) * (fa w * fb w * fb w)
       + (2) * (fa w * fa w * fb w))
    (fun w => (1277238727851 / 2111450000) * (fd w * fd w)
       + (41916492482587771 / 1052211403237500) * (fc w * fd w)
       + (18671545473515149 / 166938793410403125) * (fc w * fc w)
       + (-218132749 / 5758500) * (fb w * fb w * fd w)
       + (302938291 / 3045386250) * (fb w * fb w * fc w)
       + (1 / 125) * (fb w * fb w * fb w * fb w)
       + (-570602737 / 14396250) * (fa w * fb w * fd w)
       + (-5152995322 / 4568079375) * (fa w * fb w * fc w)
       + (22 / 25) * (fa w * fb w * fb w * fb w) + (23410003 / 1151700) * (fa w * fa w * fd w)
       + (-42638719 / 121815450) * (fa w * fa w * fc w)
       + (169 / 125) * (fa w * fa w * fb w * fb w)) := by
  refine ((je_Z2.mul je_Y2).add je_min2).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_res2 : JE (fun ε w => X2 ε w ^ 2 * X2 ε w ^ 2 * X2 ε w ^ 2 + -1 * (frobSq (FF ε w) * (X2 ε w ^ 2 * X2 ε w ^ 2))
      + min2 (FF ε w) * X2 ε w ^ 2 + -1 * (det (FF ε w) * det (FF ε w)))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0) := by
  refine ((je_V2.mul je_Y2).add ((JE.const (-1)).mul je_det2)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

end Morrey
