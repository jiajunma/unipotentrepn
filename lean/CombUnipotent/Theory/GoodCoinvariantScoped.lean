import CombUnipotent.Howe.RealTransport
import CombUnipotent.LocalAssumptions
import CombUnipotent.Theory.GoodCoinvariantRelation

/-! # Howe and finite length on the tower of actual quotients -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (Kind)
open Orbit
open scoped Classical
open GoodTower

namespace Models

variable {D : LocalData} {M : Models}

/-- The category list is used only for the general series deduction.
Every allowed pair must have actual real coordinates. -/
structure Registered (D : LocalData) (M : Models) : Prop where
  categories : ∀ s z, category (M.atlas s z) ∈ D.smoothCategories
  pairs : ∀ s z w, M.pair s z w → (M.dualPair s z w).RealModel

namespace Registered

theorem stable {D : LocalData} {M : Models} (r : M.Registered D) : M.Stable := by
  intro s z w h
  exact (r.pairs s z w h).closed

theorem howe {D : LocalData} {M : Models} (r : M.Registered D)
    {s : Kind} {z w : Signs} (hp : M.pair s z w) :
  (M.dualPair s z w).Howe := by exact (r.pairs s z w hp).duality

variable (r : Registered D M)
include r

theorem finite [LocalAssumptions D] (s : Kind) (z : Signs) (x : M.A) (hx : x ∈ M.valid s z) :
    UnitaryLift.Series (M.rep s z) (M.valid s z) x :=
  series (M.atlas s z) (LocalAssumptions.smoothFinite _ (r.categories s z)) x hx

variable (k : M.Stable)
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
