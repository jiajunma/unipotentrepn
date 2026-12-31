import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallCoordinates

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical
open Finset
variable {G K N V : Type} [Group G] [Finite G] [Group K] [Finite K] [Fintype N]
  [AddCommGroup V] [Module ℂ V]
variable {C : Type} [Fintype C] {ρ : Representation ℂ G V}
  {Q : C → FDRep ℂ G} (T : ByCells ρ Q) (B : C → Prop)

/-- The diagonal blocks restrict to a union of cells without choosing an invariant complement. -/
theorem restrict_by_cells (U : Submodule ℂ V) (hu : ∀ g, ∀ x ∈ U, ρ g x ∈ U)
    (he : U = cellSpan T.basal B) :
    Nonempty (ByCells (ρ.subrepresentation U hu) (fun c : {c // B c} ↦ Q c.val)) := by
  classical
  have hrange : LinearMap.range U.subtype = cellSpan T.basal B := by
    rw [U.range_subtype]
    exact he
  have hinj : Function.Injective U.subtype := U.injective_subtype
  refine ⟨{
    I := fun c : {c // B c} => T.I c.val
    finite := fun c => T.finite c.val
    basal := basisIn T.basal (selectedIndices T.I B) U.subtype hinj hrange
    localBasis := fun c : {c // B c} => T.localBasis c.val
    entry := ?_
  }⟩
  intro g c i j
  have hsub :
      U.subtype ((ρ.subrepresentation U hu) g
        (basisIn T.basal (selectedIndices T.I B) U.subtype hinj hrange ⟨c, j⟩)) =
      ρ g (U.subtype
        (basisIn T.basal (selectedIndices T.I B) U.subtype hinj hrange ⟨c, j⟩)) := rfl
  refine Eq.trans (basisIn_coordinates T.basal (selectedIndices T.I B) U.subtype hinj hrange
    ((ρ.subrepresentation U hu) g
      (basisIn T.basal (selectedIndices T.I B) U.subtype hinj hrange ⟨c, j⟩))
    ⟨c, i⟩) ?_
  rw [hsub, basisIn_apply T.basal (selectedIndices T.I B) U.subtype hinj hrange]
  exact T.entry g c.val i j

end BMSZ.Counting.Continuation.AV
