import CombUnipotent.Cartans.RealMatrixPosition
import CombUnipotent.Cartans.RealMatrixOrientationMatrix

/-! # Conjugacy and the determinant on the normalizer of each presented Cartan -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K N : Subgroup (V ≃ₗ[ℂ] V)} {f g : V ≃ₗ[ℂ] V}

variable {I J : Type} [Fintype I] [Fintype J] {D : FormData I} {E : FormData J}
  {S : Set (Vec I)} {T : Set (Vec J)}

namespace Position
variable (a : Position C H D S) (b : Position C K D S)

/-- The canonical transporter between two copies described using the same standard coordinates. -/
def carrier : V ≃ₗ[ℂ] V := a.P.map.trans b.P.map.symm

theorem carries : Sends C (a.carrier b) H K := by
  apply a.sends b
  · let F := a.P.trans b.P.symm
    exact ⟨F.B,fun x ↦ (F.J x).symm⟩
  · have he : a.through b (a.carrier b) = LinearEquiv.refl _ _ := by
      apply LinearEquiv.ext
      intro y
      obtain ⟨x,rfl⟩ := a.P.map.surjective y
      rw [through_map]
      exact b.P.map.apply_symm_apply _
    rw [he]
    exact ⟨fun z hz ↦ ⟨z,hz,fun _ ↦ rfl⟩,fun z hz ↦ ⟨z,hz,fun _ ↦ rfl⟩⟩

theorem normalizer (f : V ≃ₗ[ℂ] V) :
    Sends C f H H ↔ f ∈ C.realGroup ∧ across (a.P.transfer f) S S :=
  ⟨fun h ↦ ⟨h.real,a.moves a h⟩,fun h ↦ a.sends a h.1 h.2⟩

include a in
theorem reversing : Reversing C H ↔ ∃ g : Vec I ≃ₗ[ℂ] Vec I,
    g ∈ D.space.realGroup ∧ across g S S ∧ LinearMap.det g.toLinearMap = -1 := by
  constructor
  · rintro ⟨f,hf,hd⟩
    exact ⟨a.P.transfer f,a.P.transfer_real hf.real,a.moves a hf,(a.P.transfer_det _).trans hd⟩
  · rintro ⟨g,hg,hc,hd⟩
    refine ⟨a.P.symm.transfer g,(a.normalizer _).mpr ⟨a.P.symm.transfer_real hg,?_⟩,
      (a.P.symm.transfer_det _).trans hd⟩
    rwa [show a.P.transfer (a.P.symm.transfer g) = g from a.P.symm.transfer_back g]
end Position

variable {p q : ℕ}

theorem TypeD.reversing {x : CartanD.Shape p q} (h : TypeD H C x) :
    Reversing C H ↔ 0 < x.s + x.r + x.split := by
  obtain ⟨a⟩ := position_iff.mp h
  exact a.reversing.trans (TypeDModel.negative_linear _ _ _ _)

theorem TypeD.orth {x y : CartanD.Shape p q} (h : TypeD H C x) (k : TypeD K C y) :
    Orth C H K ↔ x = y := by
  obtain ⟨a⟩ := position_iff.mp h
  obtain ⟨b⟩ := position_iff.mp k
  refine ⟨fun z ↦ (EvenCartan.distinct x y).mp (a.compare b z),?_⟩
  rintro rfl
  exact ⟨_,a.carries b⟩

theorem TypeB.orth {x y : CartanB.Cartan p q} (h : TypeB H C x) (k : TypeB K C y) :
    Orth C H K ↔ x = y := by
  obtain ⟨a⟩ := position_iff.mp h
  obtain ⟨b⟩ := position_iff.mp k
  refine ⟨fun z ↦ (OddCartan.distinct x y).mp (a.compare b z),?_⟩
  rintro rfl
  exact ⟨_,a.carries b⟩

end BMSZ.Counting.RealMatrix.Regular
