import CombUnipotent.Annihilator.CompactLift
import CombUnipotent.Annihilator.CompactRestrict

/-! # Finite multiplicities are closed under extensions of the test
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module BMSZ.AC BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical

variable {G E X : Type} [Group G] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X] (δ : Representation ℂ G E) (ρ : Representation ℂ G X)

theorem compact_extension (U : Subrepresentation δ)
    [FiniteDimensional ℂ (compactMaps U.toRepresentation ρ)]
    [FiniteDimensional ℂ (compactMaps U.quotient ρ)] :
    FiniteDimensional ℂ (compactMaps δ ρ) := by
  obtain ⟨T, hT⟩ := compact_restriction δ ρ U
  let q := U.toSubmodule.mkQ
  let L : compactMaps U.quotient ρ →ₗ[ℂ] compactMaps δ ρ :=
    { toFun := fun f ↦ ⟨f.val.comp q, fun k x ↦ f.property k (q x)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : T.ker ≤ L.range := by
    intro f hf
    have he : f.val.comp U.toSubmodule.subtype = 0 := by
      rw [← hT, LinearMap.mem_ker.mp hf]
      rfl
    obtain ⟨g, hg⟩ := compact_quotient_lift δ ρ U f
      (fun x hx ↦ LinearMap.congr_fun he ⟨x, hx⟩)
    exact ⟨g, Subtype.ext hg⟩
  have := Submodule.finiteDimensional_of_le hker
  have := Module.Finite.of_surjective T.quotKerEquivRange.symm.toLinearMap
    T.quotKerEquivRange.symm.surjective
  exact Module.Finite.of_submodule_quotient T.ker

end BMSZ.Counting.Continuation.AV
