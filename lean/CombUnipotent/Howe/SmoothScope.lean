import CombUnipotent.Theory.QuotientTowers
import CombUnipotent.Howe.SmoothDuality

/-!
# A simultaneous scope for the actual smooth lifts

The same scope includes all normalized choices, all the standard
categories and the actual Schrödinger pairs. Only the two pair properties and finite
length of the smooth category are needed here.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant

def scope : LocalData where
  howePairs := {W | ∃ (S A : ClassicalGroup) (Q : SchrödingerPair S A), W = Q.howePair}
  smoothCategories := smoothScope.smoothCategories

theorem registered (P : Choices) : (models P).Registered scope where
  categories s z := ⟨_,cover s z,rfl⟩
  pairs _ _ _ h := ⟨_,_,P h,native_pair P h⟩

theorem in_scope (P : Choices) : (tower P).FromPairs scope :=
  (registered P).tower (stable P)

theorem inputs : LocalAssumptions scope := by
  constructor <;> simp [scope,smoothScope]
  · exact fun _ _ Q ↦ Q.howe
  · exact fun _ _ Q ↦ Q.howeClosure
  · exact fun _ d ↦ finite d

end BMSZ.Howe.SmoothTower
