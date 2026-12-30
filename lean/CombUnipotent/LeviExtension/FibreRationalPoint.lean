import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # A maximal quotient arguments give the required Ω-point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

/-- A maximal quotient arguments give the required Ω-point. -/
theorem fibre_rational_point {Ω B : Type} [Field Ω] [CommRing B] [IsAlgClosed Ω] [Algebra Ω B] [Algebra.FiniteType Ω B] [Nontrivial B] : Nonempty (B →ₐ[Ω] Ω) := by
  classical
  obtain ⟨I, hI⟩ := Ideal.exists_maximal B
  letI : I.IsMaximal := hI
  let L := B ⧸ I
  letI : Field L := Ideal.Quotient.field I
  let q : B →ₐ[Ω] L := Ideal.Quotient.mkₐ Ω I
  letI : Algebra.FiniteType Ω L := by
    first
    | infer_instance
    | exact Algebra.FiniteType.of_surjective q (by
        intro x
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨b, hb⟩)
  letI : Module.Finite Ω L := finite_of_finite_type_of_isJacobsonRing Ω L
  letI : Algebra.IsAlgebraic Ω L := by
    first
    | infer_instance
    | exact Algebra.IsAlgebraic.of_finite Ω L
    | exact Algebra.IsAlgebraic.of_finite (R := Ω) (A := L)
    | haveI : Algebra.IsIntegral Ω L := by infer_instance
      exact Algebra.IsIntegral.isAlgebraic
  let ℓ : L →ₐ[Ω] Ω := IsAlgClosed.lift (M := Ω) (R := Ω) (S := L)
  exact ⟨ℓ.comp q⟩

end BMSZ.Theory.LeviExtension.Effective
