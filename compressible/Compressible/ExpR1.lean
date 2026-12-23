import Mathlib
import Compressible.ExpA

/-! # Residual of the approximate root 0

Generated file; every identity is checked by Lean. -/

open Matrix

namespace Morrey


theorem je_Y0 : JE (fun ε w => X0 ε w * X0 ε w)
    (fun w => (1))
    (fun w => (2) * (fa w))
    (fun w => (-21140 / 1047) * (fd w) + (3541654 / 12181545) * (fc w) + (5 / 3) * (fa w * fa w))
    (fun w => (-23201999 / 1151700) * (fa w * fd w) + (255137959 / 365446350) * (fa w * fc w)
       + (-2 / 9) * (fa w * fa w * fb w) + (2 / 3) * (fa w * fa w * fa w))
    (fun w => (766340137451 / 5067480000) * (fd w * fd w)
       + (-2511127709587297 / 841769122590000) * (fc w * fd w)
       + (32825241042450997 / 534204138913290000) * (fc w * fc w)
       + (321559 / 3455100) * (fa w * fb w * fd w)
       + (-41738759 / 1096339050) * (fa w * fb w * fc w)
       + (-46039991 / 10365300) * (fa w * fa w * fd w)
       + (44907241 / 73089270) * (fa w * fa w * fc w)
       + (-1 / 27) * (fa w * fa w * fb w * fb w) + (-2 / 9) * (fa w * fa w * fa w * fb w)
       + (1 / 27) * (fa w * fa w * fa w * fa w)) := by
  refine (je_X0.mul je_X0).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_Z0 : JE (fun ε w => X0 ε w * X0 ε w - frobSq (FF ε w))
    (fun w => (-13))
    (fun w => (2) * (fb w) + (4) * (fa w))
    (fun w => (-102304 / 1745) * (fd w) + (102085748 / 60907725) * (fc w) + (-4) * (fb w * fb w)
       + (2) * (fa w * fb w) + (-7 / 3) * (fa w * fa w))
    (fun w => (22350877 / 1151700) * (fb w * fd w) + (342215317 / 121815450) * (fb w * fc w)
       + (-149 / 1650) * (fa w * fd w) + (-383054116 / 182723175) * (fa w * fc w)
       + (-2 / 9) * (fa w * fa w * fb w) + (2 / 3) * (fa w * fa w * fa w))
    (fun w => (-1292306876629621 / 5305651560000) * (fd w * fd w)
       + (-2511127709587297 / 841769122590000) * (fc w * fd w)
       + (-433958534731767377 / 534204138913290000) * (fc w * fc w)
       + (321559 / 3455100) * (fa w * fb w * fd w)
       + (-41738759 / 1096339050) * (fa w * fb w * fc w)
       + (-46039991 / 10365300) * (fa w * fa w * fd w)
       + (44907241 / 73089270) * (fa w * fa w * fc w)
       + (-1 / 27) * (fa w * fa w * fb w * fb w) + (-2 / 9) * (fa w * fa w * fa w * fb w)
       + (1 / 27) * (fa w * fa w * fa w * fa w)) := by
  refine (je_Y0.add ((JE.const (-1)).mul je_frob)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_V0 : JE (fun ε w => (X0 ε w * X0 ε w - frobSq (FF ε w)) * (X0 ε w * X0 ε w) + min2 (FF ε w))
    (fun w => (36))
    (fun w => (12) * (fb w) + (-36) * (fa w))
    (fun w => (409216 / 1745) * (fd w) + (-1188895582 / 60907725) * (fc w) + (1) * (fb w * fb w)
       + (6) * (fa w * fb w) + (21) * (fa w * fa w))
    (fun w => (90495529 / 575850) * (fb w * fd w) + (-43219816 / 36544635) * (fb w * fc w)
       + (-44857757 / 191950) * (fa w * fd w) + (933063268 / 60907725) * (fa w * fc w)
       + (2) * (fa w * fb w * fb w) + (-12) * (fa w * fa w * fb w)
       + (-6) * (fa w * fa w * fa w))
    (fun w => (1292323101253627 / 1326412890000) * (fd w * fd w)
       + (-29091697301743007 / 210442280647500) * (fc w * fd w)
       + (134625238503889207 / 33387758682080625) * (fc w * fc w)
       + (22662883 / 1151700) * (fb w * fb w * fd w)
       + (126116237 / 365446350) * (fb w * fb w * fc w)
       + (-22974889 / 575850) * (fa w * fb w * fd w)
       + (-1507644442 / 182723175) * (fa w * fb w * fc w)
       + (67862717 / 383900) * (fa w * fa w * fd w)
       + (-252895813 / 73089270) * (fa w * fa w * fc w)
       + (7 / 3) * (fa w * fa w * fb w * fb w) + (6) * (fa w * fa w * fa w * fb w)
       + (-1 / 3) * (fa w * fa w * fa w * fa w)) := by
  refine ((je_Z0.mul je_Y0).add je_min2).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

theorem je_res0 : JE (fun ε w => X0 ε w ^ 2 * X0 ε w ^ 2 * X0 ε w ^ 2 + -1 * (frobSq (FF ε w) * (X0 ε w ^ 2 * X0 ε w ^ 2))
      + min2 (FF ε w) * X0 ε w ^ 2 + -1 * (det (FF ε w) * det (FF ε w)))
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0)
    (fun w => 0) := by
  refine ((je_V0.mul je_Y0).add ((JE.const (-1)).mul je_det2)).congr
    (fun ε w => by ring) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) (fun w => ?_) <;> ring

end Morrey
