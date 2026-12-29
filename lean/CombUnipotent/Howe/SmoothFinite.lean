import CombUnipotent.Howe.SmoothSeries
import CombUnipotent.Howe.SmoothOccurrence

/-!
# Composition series on the chosen representatives

Each subquotient and each arrow of a composition series is transported
through a topological isomorphism. This gives finite length in the
tower interface, including towers formed with different choices of
normalized oscillators.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant

variable (P : Choices)

theorem series (s : Kind) (z : Signs) (x : Index) (h : x ∈ (tower P).cw s z) :
    UnitaryLift.Series ((tower P).rep s z) ((tower P).cw s z) x :=
  GoodCoinvariant.series (atlas s z) (finite (cover s z)) x h

theorem lift_series {s : Kind} {z w : Signs} {x : Index}
    (h : dual s z w) (a : x ∈ (tower P).cw s.dual w) :
    UnitaryLift.Series ((tower P).rep s z) ((tower P).cw s z) ((tower P).lift s z w x) :=
  series P _ _ _ (closed P h a)

/-- All native smooth categories on the given classical covers. -/
def smoothScope : LocalData where
  smoothCategories := {C | ∃ (S : ClassicalGroup) (d : S.CoverData), C = smoothCategory d}

theorem smooth_finite : ∀ C ∈ smoothScope.smoothCategories, C.FiniteLength := by
  rintro _ ⟨S,d,rfl⟩
  exact finite d

theorem smooth_inputs : LocalAssumptions smoothScope := by
  constructor <;> simp [smoothScope]
  exact fun _ d ↦ finite d

end BMSZ.Howe.SmoothTower
