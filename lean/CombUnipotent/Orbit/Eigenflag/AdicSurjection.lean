import CombUnipotent.Orbit.Eigenflag.CotangentTest
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Nakayama

/-! # The cotangent criterion for surjectivity on complete rings -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open TrivSqZeroExt

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

/-- Nakayama removes the quadratic error in the cotangent test. -/
theorem tangent_injective.map_ker [IsNoetherianRing B]
    [IsAdicComplete (RingHom.ker p.toRingHom) B] (h : tangent_injective p f) :
    (RingHom.ker (p.comp f).toRingHom).map f.toRingHom = RingHom.ker p.toRingHom := by
  let I := RingHom.ker p.toRingHom
  let J := (RingHom.ker (p.comp f).toRingHom).map f.toRingHom
  have hi : J ≤ I := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hj : I ≤ J ⊔ I • I := by simpa only [sq,Ideal.smul_eq_mul] using h.cotangent
  have hs := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson
    (IsNoetherian.noetherian I) (J := ⊥) (by rw [Ideal.jacobson_bot]; exact IsAdicComplete.le_jacobson I) hj
  rwa [sup_eq_right.mpr hi,Submodule.bot_smul,sup_bot_eq,eq_comm] at hs

/-- For a complete target and precomplete source at rational
points, injectivity on dual-number tangents implies surjectivity
of the given map on elements. -/
theorem tangent_injective.surjective [IsNoetherianRing B]
    [IsAdicComplete (RingHom.ker p.toRingHom) B]
    [IsPrecomplete (RingHom.ker (p.comp f).toRingHom) A]
    (h : tangent_injective p f) : Function.Surjective f := by
  let I := RingHom.ker (p.comp f).toRingHom
  have hi : I.map f.toRingHom = RingHom.ker p.toRingHom := h.map_ker
  have : IsHausdorff (I.map f.toRingHom) B := by rw [hi]; infer_instance
  apply surjective_of_mk_map_comp_surjective (I := I) f.toRingHom
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨algebraMap K A (p b),Ideal.Quotient.eq.mpr ?_⟩
  change f (algebraMap K A (p b)) - b ∈ I.map f.toRingHom
  rw [hi,f.commutes]
  simp [RingHom.mem_ker]

end BMSZ.Orbit.Eigenflag
