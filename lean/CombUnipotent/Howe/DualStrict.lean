import CombUnipotent.Howe.DualTranspose

/-!
# Injection and surjection on the smooth duals

The image of a transpose is closed. When the original map is
injective the image contains every compact finite vector. Reversing
both pairings gives the converse implications as well.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary MeasureTheory QuotientDual
open scoped Classical
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace Contragredient

variable {A : ClassicalGroup} {d : A.CoverData} {X Y U V : Action A.G}
  {J : Pairing X.V U.V} {B : Pairing Y.V V.V}
  (a : Contragredient d (operators X) (operators U) J)
  (b : Contragredient d (operators Y) (operators V) B)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)

include a in
theorem reversed : Contragredient d (operators U) (operators X) J.flip := by
  refine ⟨a.right,a.left,a.pairing.continuous.comp continuous_swap,
    a.pairing.right,a.pairing.left,?_⟩
  intro g u x
  change J (operators X g x) u = J x (operators U g⁻¹ u)
  rw [a.pairing.adjoint,inv_inv]

theorem transpose_closed : IsClosed (Set.range (a.transpose b f hf)) :=
  closed_image d b.right.toSmoothModerate a.right _ (a.transpose_intertwines b f hf)

theorem transpose_onto (hi : Function.Injective f) :
    Function.Surjective (a.transpose b f hf) := by
  intro u
  change u ∈ Set.range (a.transpose b f hf)
  rw [← (a.transpose_closed b f hf).closure_eq]
  refine closure_mono ?_ (a.right.toSmoothModerate.compact_dense u)
  intro w hw
  obtain ⟨v,hv⟩ := a.finite_preimage b f hf hi hw
  exact ⟨v,dual_separates (fun x ↦ (a.transpose_pair b f hf x v).trans (hv x).symm) a⟩

theorem transpose_injective (hs : Function.Surjective f) :
    Function.Injective (a.transpose b f hf) := by
  intro v w h
  refine dual_separates (fun y ↦ ?_) b
  obtain ⟨x,rfl⟩ := hs y
  rw [← a.transpose_pair b f hf,← a.transpose_pair b f hf,h]

theorem transpose_twice :
    b.reversed.transpose a.reversed (a.transpose b f hf) (a.transpose_intertwines b f hf) = f := by
  apply Eq.symm
  exact transpose_unique _ _ _ _ _ fun v x ↦ (a.transpose_pair b f hf x v).symm

theorem transpose_surjective_iff : Function.Surjective (a.transpose b f hf) ↔ Function.Injective f :=
  ⟨fun h ↦ by
    have r := b.reversed.transpose_injective a.reversed _ (a.transpose_intertwines b f hf) h
    rwa [transpose_twice] at r,a.transpose_onto b f hf⟩

theorem transpose_injective_iff : Function.Injective (a.transpose b f hf) ↔ Function.Surjective f :=
  ⟨fun h ↦ by
    have r := b.reversed.transpose_onto a.reversed _ (a.transpose_intertwines b f hf) h
    rwa [transpose_twice] at r,a.transpose_injective b f hf⟩

end Contragredient
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
