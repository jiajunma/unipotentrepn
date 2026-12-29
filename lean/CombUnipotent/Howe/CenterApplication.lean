import CombUnipotent.Howe.CenterNormalized
import CombUnipotent.Howe.CombinedApplication

/-!
# The integral theorem after central transfer

On a real atlas the normalized single-group Cartan convention suffices
for both weak derivatives at all walls. The remaining registry has no
transfer rows.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open OscillatorChoice (SmoothAtlas real_weak)
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)
  (a : SmoothAtlas b) (k : Parameter) (w : WallAt b a k) (t : LieModels b)
  (hn : NormalizedModels b t) (c : Cycles b a k w t (real_weak b a))

include hn

theorem normalized_wall :
    NormalizedModels (onWall b a k w) (differential b a k w t) :=
  fun s z v ↦ hn s z v

theorem wall_transfer :
    Transfers (inputs b a k w t (real_weak b a) c) :=
  normalized_transfer (onWall b a k w) a (differential b a k w t)
    (weak b a k w (real_weak b a)) (normalized_wall b a k w t hn) c

theorem normalized_inputs_iff :
    LocalAssumptions (inputs b a k w t (real_weak b a) c) ↔
      LocalAssumptions (remaining M (inputs b a k w t (real_weak b a) c)) := by
  rw [real_inputs_iff b a k w t c]
  exact and_iff_left (wall_transfer b a k w t hn c)

theorem theorem_2_1_good_normalized
    [z : LocalAssumptions (remaining M (inputs b a k w t (real_weak b a) c))] :
    ConclusionAt (onWall b a k w) a (differential b a k w t)
      (weak b a k w (real_weak b a)) c k (z := (normalized_inputs_iff b a k w t hn c).mpr z) :=
  theorem_2_1_good_real b a k w t c (wall_transfer b a k w t hn c)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
