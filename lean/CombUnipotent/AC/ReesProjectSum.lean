import CombUnipotent.AC.Positive

/-! # Retaining a single term in a sum indexed by base orbits
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Cayley.KS BMSZ.Analysis.SectionTen.Moment.Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] (U : α → Subgroup G) (r : G → ι → ℂ)

theorem project_sum [Fintype α] (i : α)
    (P : (Stabilizer.bundles U r).K →+ (Stabilizer.bundles U r).K)
    (t : α → (Stabilizer.bundles U r).K) (h : ∀ j, P (t j) = if j = i then t j else 0) :
  P (∑ j, t j) = t i := by
  rw [map_sum]
  simp_rw [h]
  simp

end BMSZ.AC.Rees
