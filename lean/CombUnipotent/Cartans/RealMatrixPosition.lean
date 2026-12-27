import CombUnipotent.Cartans.RealMatrixTransporter

/-! # Reading real conjugacy from two standard presentations -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K N : Subgroup (V ≃ₗ[ℂ] V)} {f g : V ≃ₗ[ℂ] V}

variable {I J : Type} [Fintype I] [Fintype J] {D : FormData I} {E : FormData J}
  {S : Set (Vec I)} {T : Set (Vec J)}

structure Position (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V))
    (D : FormData I) (S : Set (Vec I)) where
  P : Isometry C D.space
  forward : ∀ h ∈ H, ∃ z ∈ S, ∀ x, P.map (h x) = scales z (P.map x)
  back : ∀ z ∈ S, ∃ h ∈ H, ∀ x, P.map (h x) = scales z (P.map x)

theorem position_iff : realizes C H D S ↔ Nonempty (Position C H D S) :=
  ⟨fun ⟨P,h,k⟩ ↦ ⟨P,h,k⟩,fun ⟨a⟩ ↦ ⟨a.P,a.forward,a.back⟩⟩

namespace Position
variable (a : Position C H D S) (b : Position C K E T)

def through (f : V ≃ₗ[ℂ] V) := a.P.map.symm.trans (f.trans b.P.map)

theorem through_map (f : V ≃ₗ[ℂ] V) (x : V) :
    a.through b f (a.P.map x) = b.P.map (f x) := by
  simp [through]

theorem moves (h : Sends C f H K) : across (a.through b f) S T := by
  constructor
  · intro z hz
    obtain ⟨g,hg,he⟩ := a.back z hz
    obtain ⟨k,hk,hf⟩ := h.forward g hg
    obtain ⟨w,hw,hm⟩ := b.forward k hk
    refine ⟨w,hw,fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := a.P.map.surjective y
    rw [← he,through_map,through_map,hf,hm]
  · intro w hw
    obtain ⟨k,hk,hm⟩ := b.back w hw
    obtain ⟨g,hg,hf⟩ := h.back k hk
    obtain ⟨z,hz,he⟩ := a.forward g hg
    refine ⟨z,hz,fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := a.P.map.surjective y
    rw [← he,through_map,through_map,hf,hm]

theorem sends (hf : f ∈ C.realGroup) (hc : across (a.through b f) S T) :
    Sends C f H K := by
  refine ⟨hf,?_,?_⟩
  · intro g hg
    obtain ⟨z,hz,he⟩ := a.forward g hg
    obtain ⟨w,hw,hm⟩ := hc.1 z hz
    obtain ⟨k,hk,hk'⟩ := b.back w hw
    refine ⟨k,hk,fun x ↦ b.P.map.injective ?_⟩
    rw [← a.through_map b,he,hm,through_map,hk']
  · intro k hk
    obtain ⟨w,hw,hk'⟩ := b.forward k hk
    obtain ⟨z,hz,hm⟩ := hc.2 w hw
    obtain ⟨g,hg,he⟩ := a.back z hz
    refine ⟨g,hg,fun x ↦ b.P.map.injective ?_⟩
    rw [← a.through_map b,he,hm,through_map,hk']

include a b in
theorem compare (h : Orth C H K) : conjugate D E S T := by
  obtain ⟨f,h⟩ := h
  have hb : ∀ x y, C.B (f x) (f y) = C.B x y := h.real.1
  have hj : ∀ x, C.J (f x) = f (C.J x) := h.real.2
  refine ⟨a.through b f,?_,?_,a.moves b h⟩
  · intro x y
    obtain ⟨u,rfl⟩ := a.P.map.surjective x
    obtain ⟨v,rfl⟩ := a.P.map.surjective y
    change E.space.B _ _ = D.space.B _ _
    rw [through_map,through_map,b.P.B,a.P.B,hb]
  · intro y
    obtain ⟨x,rfl⟩ := a.P.map.surjective y
    change a.through b f (D.space.J (a.P.map x)) = E.space.J _
    rw [← a.P.J,through_map,through_map,← b.P.J,hj]
end Position

end BMSZ.Counting.RealMatrix.Regular
