import CombUnipotent.Moment.Peak
import CombUnipotent.Moment.Uniqueness

/-! # Recovering (9.8) from highest vectors in the graded decomposition -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Strings
open ClassicalSpace SYD Complex StringSpace
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable {T : Module.End ℂ V} {n : ℕ}

/-- The copy of the highest line of a standard string. Its vectors have
length n+1 and remain independent modulo longer strings. -/
structure Peak (T : Module.End ℂ V) (n : ℕ) (i : W →ₗ[ℂ] V) : Prop where
  level : ∀ x, i x ∈ Orbit.level T n
  independent : ∀ x, i x ∈ Orbit.level T (n+1) → x = 0
  grade : ∀ x, C.S (i x) = i (orientation D.d n • D.S x)

namespace Peak

variable {C : ClassicalSpace V} {D : ClassicalSpace W} {i : W →ₗ[ℂ] V}

theorem of_L (hl : ∀ x, i x ∈ Orbit.level T n)
    (hi : ∀ x, i x ∈ Orbit.level T (n+1) → x = 0) (hd : C.d = D.d * (-1)^n)
    (hs : ∀ x, C.L (i x) = phase ((-1 : ℂ)^n) • i (D.L x)) : Peak C D T n i := by
  refine ⟨hl,hi,fun x ↦ ?_⟩
  rw [S,LinearMap.smul_apply,hs,hd,D.L_eq_phase_S,map_smul,map_smul,
    smul_smul,smul_smul,← high_phase,orientation_spec]

variable (h : Peak C D T n i)
include h

theorem bound [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {a : ℂ} (ha : a*a = 1) :
    finrank ℂ (eigenspace D.S a) ≤ finrank ℂ (C.kernelEndPiece T n a) := by
  obtain ⟨b,hb,he⟩ := grade_choice D n ha
  rw [he]
  have hm (x : eigenspace D.S b) : i x ∈ C.kernelEnd T n a := by
    refine ⟨⟨(h.level x).1,mem_eigenspace_iff.mpr ?_⟩,(h.level x).2⟩
    rw [h.grade,mem_eigenspace_iff.mp x.prop,smul_smul,hb,map_smul]
  let f := (i.domRestrict (eigenspace D.S b)).codRestrict _ hm
  let Q := (C.kernelEnd T (n+1) a).comap (C.kernelEnd T n a).subtype
  refine finrank_le_finrank_of_injective (f := Q.mkQ ∘ₗ f) ?_
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hz := (Submodule.Quotient.mk_eq_zero _).mp hx
  change i x.val ∈ C.kernelEnd T (n+1) a at hz
  exact Subtype.ext (h.independent x ⟨hz.1.1,hz.2⟩)

theorem dominates [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    D.gradingSignature ≤ Signed.pair C T n :=
  ⟨h.bound (one_mul _),h.bound (by simp)⟩

end Peak

end Strings

end BMSZ.Moment
