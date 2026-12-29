import CombUnipotent.LeviExtension.LiftGrading
import CombUnipotent.LeviExtension.LiftStages
import CombUnipotent.LeviExtension.LatticePoints

/-! # The compact generating lifts and their block coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace CompactLift
open Columns

variable {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  {A : Submodule Plane Y} {F : ℕ → End ℂ Y} {D : Q.g → End Plane Y}
  {e : Y →ₗ[ℂ] X}

/-- A finite set of available homogeneous lifts whose enlargement
evaluates onto the whole pair module. -/
theorem enlarged_onto (M : HC s X) (A : Submodule Plane Y)
    (hw : Submodule.span ℂ (homogeneous F) = ⊤) (he : Function.Surjective e)
    (hd : ∀ a y, e (D a y) = M.D a (e y))
    (U : Submodule ℂ X) [FiniteDimensional ℂ U] (hg : ∀ x, ∃ n, x ∈ M.stage U n) :
    ∃ T : Finset Y, (T : Set Y) ⊆ homogeneous F ∧
      ((enlarge A D T).restrictScalars ℂ).map e = ⊤ := by
  obtain ⟨T,ht,hu⟩ := finite_lifts e he _ hw U
  refine ⟨T,ht,range_top M U hg e _ ?_ ?_⟩
  · exact hu.trans (Submodule.map_mono (Submodule.span_le.mpr lifts_mem))
  · exact fun a y hy ↦ ⟨D a y,enlarged_stable a y hy,hd a y⟩

/-- Only compact coordinates of the full evaluated space are needed.
The selected coordinates may also consist of a finite sum of types. -/
theorem full_block {ι : Type} {L : Submodule Plane Y}
    (π : Y →ₗ[Plane] (ι → Plane)) (c : X →ₗ[ℂ] (ι → ℂ)) (hc : Function.Surjective c)
    (hπ : ∀ y i, MvPolynomial.eval ![1,0] (π y i) = c (e y) i)
    (hl : (L.restrictScalars ℂ).map e = ⊤) :
    FullAt ![1,0] (L.map π) := by
  intro w
  obtain ⟨x,rfl⟩ := hc w
  have hx : x ∈ (L.restrictScalars ℂ).map e := hl.symm ▸ Submodule.mem_top
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨π y,⟨y,hy,rfl⟩,funext (hπ y)⟩

end CompactLift
end BMSZ.Theory.LeviExtension
