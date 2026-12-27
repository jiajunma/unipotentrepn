import CombUnipotent.Cartans.RealMatrixPullback

/-! # Moving the entire special real centralizer to the original classical space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V W U : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
  [Module ℂ V] [Module ℂ W] [Module ℝ U]
  {C : ClassicalSpace V} {D : ClassicalSpace W}

namespace Isometry
variable (P : Isometry C D)

theorem transfer_back (g : V ≃ₗ[ℂ] V) : P.symm.transfer (P.transfer g) = g := by
  apply LinearEquiv.ext
  intro x
  change P.map.symm (P.transfer g (P.map x)) = g x
  rw [P.transfer_map,P.map.symm_apply_apply]

theorem transfer_iff (g : V ≃ₗ[ℂ] V) : P.transfer g ∈ D.realGroup ↔ g ∈ C.realGroup :=
  ⟨fun h ↦ P.transfer_back g ▸ P.symm.transfer_real h,P.transfer_real⟩

theorem centralizer_iff (F : Toral D U) (g : V ≃ₗ[ℂ] V) :
    g ∈ centralizer C (Set.range (P.pull F).op) ↔
      P.transfer g ∈ centralizer D (Set.range F.op) := by
  refine and_congr (P.transfer_iff g).symm (and_congr ?_ ?_)
  · rw [P.transfer_det]
  · constructor
    · rintro h _ ⟨u,rfl⟩
      exact (P.transfer_pull _ _).mp (h _ ⟨u,rfl⟩)
    · rintro h _ ⟨u,rfl⟩
      exact (P.transfer_pull _ _).mpr (h _ ⟨u,rfl⟩)

theorem realize {I : Type} [Fintype I] (F : Toral D U)
    {E : FormData I} {T : Set (FormData.Vec I)}
    (h : realizes D (centralizer D (Set.range F.op)) E T) :
    realizes C (centralizer C (Set.range (P.pull F).op)) E T := by
  obtain ⟨Q,hq,hq'⟩ := h
  refine ⟨P.trans Q,?_,?_⟩
  · intro g hg
    obtain ⟨z,hz,hg⟩ := hq _ ((P.centralizer_iff F g).mp hg)
    refine ⟨z,hz,fun x ↦ ?_⟩
    change Q.map (P.map (g x)) = _
    rw [← P.transfer_map,hg]
    rfl
  · intro z hz
    obtain ⟨f,hf,he⟩ := hq' z hz
    let g := P.symm.transfer f
    have ht : P.transfer g = f := P.symm.transfer_back f
    refine ⟨g,(P.centralizer_iff F g).mpr (ht.symm ▸ hf),fun x ↦ ?_⟩
    change Q.map (P.map (g x)) = _
    rw [← P.transfer_map,ht,he]
    rfl
end Isometry

end BMSZ.Counting.RealMatrix.Regular
