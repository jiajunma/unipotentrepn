import CombUnipotent.Cartans.RealMatrixPositionNormalizer
import CombUnipotent.Cartans.RealMatrixSODeterminant

/-! # Conjugating a presented Cartan by a compact real element -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K N : Subgroup (V ≃ₗ[ℂ] V)} {f g : V ≃ₗ[ℂ] V}

variable {I J : Type} [Fintype I] [Fintype J] {D : FormData I} {E : FormData J}
  {S : Set (Vec I)} {T : Set (Vec J)}

def moved (f : V ≃ₗ[ℂ] V) (H : Subgroup (V ≃ₗ[ℂ] V)) :=
  H.map (MulAut.conj f).toMonoidHom

theorem to_moved (hf : f ∈ C.realGroup) (H : Subgroup (V ≃ₗ[ℂ] V)) :
    Sends C f H (moved f H) := by
  have he (g : V ≃ₗ[ℂ] V) (x : V) : f (g x) = MulAut.conj f g (f x) := by
    change f (g x) = f (g (f.symm (f x)))
    rw [f.symm_apply_apply]
  refine ⟨hf,fun g hg ↦ ⟨_,⟨g,hg,rfl⟩,he g⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g,hg,he g⟩

def compactIso (hf : f ∈ C.compactGroup) : Isometry C C where
  map := f
  B := hf.1.1
  J x := (hf.1.2 x).symm
  h := (C.mem_compactGroup.mp hf).2

def Position.move (a : Position C H D S) (hf : f ∈ C.compactGroup) :
    Position C (moved f H) D S where
  P := (compactIso hf).symm.trans a.P
  forward k hk := by
    obtain ⟨g,hg,hm⟩ := (to_moved hf.1 H).back k hk
    obtain ⟨z,hz,he⟩ := a.forward g hg
    refine ⟨z,hz,fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := f.surjective y
    change a.P.map (f.symm _) = scales z (a.P.map (f.symm _))
    rw [← hm,f.symm_apply_apply,f.symm_apply_apply,he]
  back z hz := by
    obtain ⟨g,hg,he⟩ := a.back z hz
    obtain ⟨k,hk,hm⟩ := (to_moved hf.1 H).forward g hg
    refine ⟨k,hk,fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := f.surjective y
    change a.P.map (f.symm _) = scales z (a.P.map (f.symm _))
    rw [← hm,f.symm_apply_apply,f.symm_apply_apply,he]

theorem TypeD.move {p q : ℕ} {x : CartanD.Shape p q} (h : TypeD H C x)
    (hf : f ∈ C.compactGroup) : TypeD (moved f H) C x := by
  obtain ⟨a⟩ := position_iff.mp h
  exact position_iff.mpr ⟨a.move hf⟩

end BMSZ.Counting.RealMatrix.Regular
