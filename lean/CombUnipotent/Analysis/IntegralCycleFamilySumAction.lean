import CombUnipotent.Analysis.StarCompactFamily

/-! # Diagonal action on a finite product of representation spaces -/

noncomputable section

namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds.Globalization
open StarExact StarExact.IntegralTests

variable {G I : Type} [Group G]
  {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]

def sumAction (u : ∀ i, G →* (E i →L[ℂ] E i)) :
    G →* ((∀ i, E i) →L[ℂ] (∀ i, E i)) where
  toFun := piAct (fun i ↦ ⇑(u i))
  map_one' := by
    ext x i
    change u i 1 (x i) = x i
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x i
    change u i (g*h) (x i) = u i g (u i h (x i))
    rw [map_mul]
    rfl

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds.Globalization
