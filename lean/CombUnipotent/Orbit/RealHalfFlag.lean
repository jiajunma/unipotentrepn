import CombUnipotent.Orbit.OrthogonalOrbits
import CombUnipotent.Orbit.VeryEvenInduction

/-! # Real matrices in a specified special branch of a doubled diagram -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace HalfFlag

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T S : Module.End ℂ V} {xs : DualPart} {P : Submodule ℂ V}

theorem RealElement.half (ht : RealElement C T) : Isotropic C (space T) := by
  refine ⟨?_,null ht.skew⟩
  have hs (i) : Hermitian.Stable C.J (stage T i) := by
    induction i with
    | zero =>
      intro x hx
      rw [stage,Submodule.mem_bot] at hx
      rw [hx,map_zero]
      exact Submodule.zero_mem _
    | succ i ih =>
      refine ih.sup ?_
      rintro x ⟨hx,y,hy⟩
      exact ⟨ht.stable_ker _ x hx,C.J y,by rw [ht.J_pow,hy]⟩
  rw [space_stages]
  intro x hx
  rw [Submodule.mem_iSup_of_directed _ (stage_mono T).directed_le] at hx ⊢
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,hs i x hi⟩

theorem RealElement.conjugate (ht : RealElement C T) {f : V ≃ₗ[ℂ] V}
    (hf : f ∈ C.realGroup) : RealElement C (f.conj T) :=
  (Conjugate.of_preserves (C := C) (D := C) (e := f) ⟨rfl,rfl,hf.1,hf.2⟩ T).realElement ht

namespace HalfFlag

variable [FiniteDimensional ℂ V]

/-- Transport a real matrix to a prescribed real inducing flag. -/
theorem real_over_flag (ht : RealElement C T) (hc : HasColumns T xs) (hp : Isotropic C P)
    (hd : finrank ℂ (space T) = finrank ℂ P) :
    ∃ S, RealElement C S ∧ HasColumns S xs ∧ space S = P := by
  obtain ⟨f,hf,hm⟩ := ht.half.compact_transitive hp hd
  have hi := Conjugate.of_preserves (C := C) (D := C) (e := f) ⟨rfl,rfl,hf.1.1,hf.1.2⟩ T
  exact ⟨_,hi.realElement ht,hc.conj f,(equivariant hi.act).symm.trans hm⟩

/-- As soon as there is a real matrix of the shape, the flag test
for a special branch is equivalent to actual matrix existence. -/
theorem real_matrix_iff (ht : T ∈ C.g) (hc : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE)
    (hu : RealElement C S) (hk : HasColumns S (glRaw [] xs)) :
    (∃ U, RealElement C U ∧ SpecialOrbit C T U) ↔ Realized C (space T) := by
  constructor
  · rintro ⟨U,hv,h⟩
    exact ⟨_,hv.half,h.space.symm le_rfl⟩
  rintro ⟨P,hp,h⟩
  obtain ⟨U,hv,hq,hp'⟩ := real_over_flag hu hk hp (by
    obtain ⟨_,h',_⟩ := h
    exact (dim_space hk hs).trans ((dim_space hc hs).symm.trans h'.dim.symm))
  refine ⟨U,hv,(very_even_special ht hv.skew hc hs).mpr ⟨hq,?_⟩⟩
  rw [hp']
  exact h.symm le_rfl

end HalfFlag
end BMSZ.Orbit
