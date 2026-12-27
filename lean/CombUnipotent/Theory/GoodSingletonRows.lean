import CombUnipotent.Theory.GoodSingletonZero

/-! # The local rows with the singleton hypothesis removed -/

noncomputable section

namespace BMSZ.Theory.GoodSingleton
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds GoodParameter
open Analysis.Heisenberg Analysis.SectionTen

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D)

/-- The elementary rows need only the original oscillator to be a
nonzero locally convex space. At the origin the geometric cycle
reading and the orbit tests are still supplied. -/
structure Data : Prop where
  smooth : b.Categories
  pairs : Catalog.Pairs M
  nonzero : Nonzero M
  constants : b.Constants
  actions : ∀ k, b.stage k ∈ D.cycleStages
  origin : ∀ {xs : DualPart} (t : Paint xs), (b.stages.obj t).sig.dim ≤ 1 →
    Nonempty (Catalog.Origin D (b.stages.obj t))
  doubled : ∀ {xs : DualPart} {x : ℕ} (t : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj t).sig.dim),
    Nonempty (Doubled D (M.tensors r.stable) (b.coordinates r pairs)
      ((Catalog.category r smooth).continuous_neg (Catalog.components r smooth)) t hd)

namespace Data
variable {b r} (m : Data b r)
include m

theorem rows :
    b.Local r m.pairs (Catalog.category r m.smooth) (Catalog.components r m.smooth) where
  constants := m.constants
  actions := m.actions
  origin := m.origin
  tiny p h X _ := GoodSingleton.tiny (Catalog.category r m.smooth)
    ((b.coordinates r m.pairs).out p) (b.stages.labels p) (b.stages.labels p.tail) h (b.covers p) X
  doubled := m.doubled

theorem spaces : (M.tensors r.stable).ZeroSpace (b.charts r) :=
  zeroSpace b r m.smooth m.nonzero

end Data

end BMSZ.Theory.GoodSingleton
