import CombUnipotent.Orbit.Eigenflag.SurjectiveModScalar
import CombUnipotent.Orbit.Eigenflag.InjectiveModScalar
import CombUnipotent.Orbit.Eigenflag.CoordinatesMultiple
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Noetherian.Basic

/-! # Lifting a specified basis across a regular scalar -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module

variable {R S M L ι : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup L] [Module S L]
    [IsNoetherianRing R] [Module.Finite R M] [Fintype ι]
    {I : Ideal R} {s : R}

/-- Any lifts of the given reduced basis work. Surjectivity of reduction itself
follows from the lifts and is not required separately. -/
theorem scalar_basis (q : R →+* S) (hq : Function.Surjective q)
    (hq0 : ∀ x, q x = 0 ↔ s ∣ x)
    (hs : s ∈ I) (hi : I ≤ Ideal.jacobson ⊥)
    (hr : ∀ y : M, s • y = 0 → y = 0)
    (red : M →+ L) (hsm : ∀ a y, red (a • y) = q a • red y)
    (hker : ∀ y, red y = 0 ↔ ∃ z, y = s • z)
    (b : Basis ι S L) (v : ι → M) (hv : ∀ i, red (v i) = b i) :
    ∃ B : Basis ι R M, ∀ i, B i = v i := by
  classical
  let a := Pi.basisFun R ι
  let f : (ι → R) →ₗ[R] M := a.constr R v
  have hf (i : ι) : f (a i) = v i := a.constr_basis R v i
  have hred (c : ι → R) :
      red (f c) = b.equivFun.symm (fun i ↦ q (c i)) := by
    have e : ∑ i, c i • a i = c := (Pi.basisFun R ι).sum_equivFun c
    calc
      red (f c) = red (f (∑ i, c i • a i)) := by rw [e]
      _ = b.equivFun.symm (fun i ↦ q (c i)) := by
        rw [map_sum,map_sum,b.equivFun_symm_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,hf,hsm,hv]
  have hsur : Function.Surjective f := by
    refine surjective_mod_scalar f hs hi ?_
    intro z
    choose c hc using fun i ↦ hq (b.equivFun (red z) i)
    have e : red (z - f c) = 0 := by
      rw [map_sub,hred,show (fun i ↦ q (c i)) = b.equivFun (red z) from funext hc,
        LinearEquiv.symm_apply_apply,sub_self]
    obtain ⟨y,hy⟩ := (hker _).mp e
    exact ⟨c,y,by rw [← hy,add_sub_cancel]⟩
  have hinj : Function.Injective f := by
    refine injective_mod_scalar f hs hi hr ?_
    intro c hc
    have e : (fun i ↦ q (c i)) = 0 := by
      apply b.equivFun.symm.injective
      rw [← hred,hc,map_zero,map_zero]
    exact coordinates_multiple q hq0 c (fun i ↦ congrFun e i)
  exact ⟨a.map (LinearEquiv.ofBijective f ⟨hinj,hsur⟩),hf⟩

end BMSZ.Orbit.Eigenflag
