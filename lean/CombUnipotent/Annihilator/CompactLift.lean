import CombUnipotent.Howe.CompactTests
import CombUnipotent.Annihilator.HarishChandra

/-! # Compact tests and quotient intertwiners
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module BMSZ.AC BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical

variable {G E X : Type} [Group G] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X] (δ : Representation ℂ G E) (ρ : Representation ℂ G X)

theorem compact_maps_equiv :
  Nonempty (compactMaps δ ρ ≃ₗ[ℂ] δ.IntertwiningMap ρ) := by
  refine ⟨{ toFun := fun f ↦ ⟨f.val, fun g ↦ LinearMap.ext (f.prop g)⟩
            invFun := fun f ↦ ⟨f.toLinearMap, fun g x ↦ LinearMap.congr_fun (f.isIntertwining' g) x⟩
            left_inv := fun f ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun f g ↦ rfl
            map_smul' := fun c f ↦ rfl }⟩

theorem compact_quotient_lift (U : Subrepresentation δ) (f : compactMaps δ ρ)
    (hf : ∀ x ∈ U.toSubmodule, f.val x = 0) :
    ∃ g : compactMaps U.quotient ρ, g.val.comp U.toSubmodule.mkQ = f.val := by
  refine ⟨⟨U.toSubmodule.liftQ f.val (show U.toSubmodule ≤ LinearMap.ker f.val from fun x hx ↦ hf x hx), ?_⟩, ?_⟩
  · intro k y
    obtain ⟨x, rfl⟩ := U.toSubmodule.mkQ_surjective y
    exact f.property k x
  · ext x
    rfl

end BMSZ.Counting.Continuation.AV
