import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Exactness

/-! # The point of a quotient of a complete ring -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

/-- A quotient of a complete Noetherian algebra at the image
of its ideal of definition is complete and separated. -/
theorem quotient_complete [IsNoetherianRing A] (I J : Ideal A) [IsAdicComplete I A] :
    IsAdicComplete (I.map (Ideal.Quotient.mk J)) (A ⧸ J) := by
  apply (IsAdicComplete.map_algebraMap_iff (S := A ⧸ J) I (A ⧸ J)).mpr
  refine (isAdicComplete_iff I _).mpr ⟨IsHausdorff.of_le_jacobson I _
    (IsAdicComplete.le_jacobson I),AdicCompletion.of_surjective_iff.mp ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := AdicCompletion.map_surjective I (Submodule.mkQ_surjective J) x
  obtain ⟨a,rfl⟩ := AdicCompletion.of_surjective I A y
  exact ⟨_,(AdicCompletion.map_of I J.mkQ a).symm⟩

theorem quotient_point_complete [IsNoetherianRing A] (J : Ideal A)
    (q : A ⧸ J →ₐ[K] K)
    [IsAdicComplete (RingHom.ker (q.comp (Ideal.Quotient.mkₐ K J)).toRingHom) A] :
    IsAdicComplete (RingHom.ker q.toRingHom) (A ⧸ J) := by
  let I := RingHom.ker (q.comp (Ideal.Quotient.mkₐ K J)).toRingHom
  have hi : I.map (Ideal.Quotient.mk J) = RingHom.ker q.toRingHom := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hy
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨a,hy,rfl⟩
  rw [← hi]
  exact quotient_complete I J

end BMSZ.Orbit.Eigenflag
