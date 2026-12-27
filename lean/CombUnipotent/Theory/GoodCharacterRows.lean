import CombUnipotent.Theory.GoodCharacterScope

/-! # The geometric rows without a character action hypothesis -/

noncomputable section

namespace BMSZ.Theory.GoodCharacter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter GoodSingleton
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace.PolarOrbit
open _root_.ACResult _root_.ILS Orbit.MYD

variable {D : LocalData} {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {L : Stages} {b : Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {xs : DualPart} {x : ℕ} {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

def family (m : Doubled D W b c p hd) : Doubled (expanded D) W b c p hd :=
  {m with scope := m.scope}

variable [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D)

/-- The geometric data left after verifying both sign actions. -/
structure Data : Prop where
  smooth : b.Categories
  pairs : Catalog.Pairs M
  nonzero : GoodSingleton.Nonzero M
  constants : b.Constants
  origin : ∀ {xs : DualPart} (t : Paint xs), (b.stages.obj t).sig.dim ≤ 1 →
    Nonempty (Catalog.Origin D (b.stages.obj t))
  doubled : ∀ {xs : DualPart} {x : ℕ} (t : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj t).sig.dim),
    Nonempty (Doubled D (M.tensors r.stable) (b.coordinates r pairs)
      ((Catalog.category r smooth).continuous_neg (Catalog.components r smooth)) t hd)

namespace Data
variable {b r} (m : Data b r)
include m

theorem rows : GoodSingleton.Data (catalog b) (registered r) where
  smooth := smoothness b m.smooth
  pairs := m.pairs
  nonzero := m.nonzero
  constants := m.constants
  actions := covered b
  origin t ht := by
    obtain ⟨u⟩ := m.origin t ht
    exact ⟨⟨u.tests,u.registered,u.read⟩⟩
  doubled t ht := by
    obtain ⟨u⟩ := m.doubled t ht
    exact ⟨family u⟩

end Data

end BMSZ.Theory.GoodCharacter
