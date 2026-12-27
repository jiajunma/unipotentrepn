import CombUnipotent.Theory.GoodCoinvariantTower

/-! # Howe and finite length on the tower of actual quotients -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower

namespace Models

variable {D : LocalData} [LocalAssumptions D] {M : Models}

structure Registered (D : LocalData) (M : Models) : Prop where
  categories : ∀ s z, category (M.atlas s z) ∈ D.smoothCategories
  pairs : ∀ s z w, M.pair s z w → M.dualPair s z w ∈ D.howePairs

namespace Registered
variable (r : Registered D M) {s : Kind} {z w : Signs} {x y : M.A}
include r

theorem stable : M.Stable := fun s z w h ↦ LocalAssumptions.howeClosure _ (r.pairs s z w h)

theorem howe (hp : M.pair s z w) : (M.dualPair s z w).Howe :=
  LocalAssumptions.howeBilinear _ (r.pairs s z w hp)

theorem finite (s : Kind) (z : Signs) (x : M.A) (hx : x ∈ M.valid s z) :
    UnitaryLift.Series (M.rep s z) (M.valid s z) x :=
  series (M.atlas s z) (LocalAssumptions.smoothFinite _ (r.categories s z)) x hx

variable (k : M.Stable)
omit r in
theorem related (h : (M.tower k).Corresponds s z w x y) :
    (M.dualPair s z w).Related (M.rep s.dual w x) (M.rep s z y) := by
  obtain ⟨hp,⟨hx,sx⟩,⟨hy,sy⟩,f⟩ := h
  have q := Pair.projection (P := M.dualPair s z w) (X := M.rep s.dual w x)
    ((M.tower k).coinvariants hp hx)
  exact q.related ((M.atlas s.dual w).member x hx) sx ((M.atlas s z).member y hy) sy f

theorem duality : (M.tower k).HoweDuality where
  target {s z w x y v} h g := by
    obtain ⟨i,hi⟩ := (r.howe h.1).target (related k h) (related k g)
    exact (M.atlas s z).separate y h.2.2.1.1 v g.2.2.1.1 ⟨matchOfEquiv i hi⟩
  source {s z w x u y} h g := by
    obtain ⟨i,hi⟩ := (r.howe h.1).source (related k h) (related k g)
    exact (M.atlas s.dual w).separate x h.2.1.1 u g.2.1.1 ⟨matchOfEquiv i hi⟩

theorem multiplicity : (M.tower k).HoweMultiplicity := by
  intro s z w x y h hx hy
  have q := Pair.projection (P := M.dualPair s z w) (X := M.rep s.dual w x)
    ((M.tower k).coinvariants h hx.1)
  exact q.multiplicity (r.howe h) ((M.atlas s.dual w).member x hx.1) hx.2
    ((M.atlas s z).member y hy.1) hy.2

end Registered
end Models

end BMSZ.Theory.GoodCoinvariant
