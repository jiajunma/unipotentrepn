import CombUnipotent.Theory.SiegelRegisteredCompared

/-! # Underlying marked stages and the smooth category are unchanged -/

noncomputable section

namespace BMSZ.Theory.SiegelRegistered
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open GoodIntegral GoodCoinvariant GoodParameter GoodOscillator GoodDifferential
open DualPart Orbit Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
variable (D : LocalData) {M : Models}
attribute [local instance] assumptions
variable [LocalAssumptions (trim D)] (b : Catalog (trim D) M)
  (r : M.Registered (trim D)) (t : LieModels b)

theorem same_stages : (catalog D b).stages = b.stages := rfl

theorem same_stable : ((registered D).mpr r).stable = r.stable := rfl

theorem same_models {xs : DualPart} (p : Paint xs) :
    (lie D t).model p = t.model p := rfl

omit [LocalAssumptions (trim D)] in
theorem groups (g : Groups b) : Groups (catalog D b) where
  smooth s z h := by
    obtain ⟨a,c,e,f,d,l,t⟩ := g.smooth s z h
    exact ⟨a,c,e,f,d,l,t⟩
  pairs := g.pairs
  nonzero := g.nonzero
  constants := g.constants

theorem same_coordinates (g : Catalog.Pairs M) :
    (catalog D b).coordinates ((registered D).mpr r) g = b.coordinates r g := rfl

end BMSZ.Theory.SiegelRegistered
