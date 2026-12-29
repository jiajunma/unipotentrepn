import CombUnipotent.Howe.CompactTests
import CombUnipotent.Annihilator.HarishChandra

/-! # Restriction of the compact test space
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module BMSZ.AC BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical

variable {G E X : Type} [Group G] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X] (δ : Representation ℂ G E) (ρ : Representation ℂ G X)

theorem compact_restriction (U : Subrepresentation δ) :
    ∃ T : compactMaps δ ρ →ₗ[ℂ] compactMaps U.toRepresentation ρ,
      ∀ f, (T f).val = f.val.comp U.toSubmodule.subtype := by
  let T : compactMaps δ ρ →ₗ[ℂ] compactMaps U.toRepresentation ρ :=
    { toFun := fun f ↦ ⟨f.val.comp U.toSubmodule.subtype, fun k x ↦ f.property k x.val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨T, fun _ ↦ rfl⟩

end BMSZ.Counting.Continuation.AV
