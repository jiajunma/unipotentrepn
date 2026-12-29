import CombUnipotent.Theory.QuotientTowers
import CombUnipotent.Howe.SmoothDuality

/-!
# Coordinates and finite length for every normalized smooth lift

The tower identifies each allowed pair directly. Only the category
list is used to compare its series with the older conditional results.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant

abbrev scope : LocalData := smoothScope

theorem registered (P : Choices) : (models P).Registered scope where
  categories s z := ⟨_,cover s z,rfl⟩
  pairs _ _ _ h := real_model P h

theorem in_scope (P : Choices) : (tower P).FromPairs scope :=
  (registered P).tower (stable P)

theorem inputs : LocalAssumptions scope := smooth_inputs

end BMSZ.Howe.SmoothTower
