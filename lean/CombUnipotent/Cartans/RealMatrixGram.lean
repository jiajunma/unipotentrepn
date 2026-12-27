import CombUnipotent.Cartans.RealMatrixLieCartan

/-! # Extending a real orthonormal family inside a conjugation-stable subspace -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

namespace RealBasis

variable {I : Type}

def projection (C : ClassicalSpace V) (y : V) : V →ₗ[ℂ] ℂ :=
  ((C.B.flip (C.J y)).comp C.L)

theorem project (x y : V) : projection C y x = C.h x y := rfl

def projectAll (C : ClassicalSpace V) (U : Submodule ℂ V) (f : I → V) : U →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi fun i ↦ (projection C (f i)).comp U.subtype

theorem perpendicular [Fintype I] (C : ClassicalSpace V) {U : Submodule ℂ V}
    (f : I → V) (hn : Fintype.card I < finrank ℂ U) :
    ∃ x ∈ U, x ≠ 0 ∧ ∀ i, C.h x (f i) = 0 := by
  have h : LinearMap.ker (projectAll C U f) ≠ ⊥ := by
    intro hz
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hz)
    rw [finrank_pi] at hle
    exact hn.not_ge hle
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨x,x.property,fun h ↦ hne (Subtype.ext h),fun i ↦ congrFun (LinearMap.mem_ker.mp hx) i⟩

theorem real_perpendicular [Fintype I] (he : C.ε*C.d = 1)
    {U : Submodule ℂ V} (hu : ∀ x ∈ U, C.J x ∈ U)
    {f : I → V} (hf : ∀ i, C.J (f i) = f i) (hn : Fintype.card I < finrank ℂ U) :
    ∃ x ∈ U, C.J x = x ∧ C.h x x = 1 ∧ ∀ i, C.h x (f i) = 0 := by
  obtain ⟨x,hx,hne,hz⟩ := perpendicular C f hn
  have hy : ∃ y ∈ U, y ≠ 0 ∧ C.J y = y ∧ ∀ i, C.h y (f i) = 0 := by
    by_cases hp : x + C.J x = 0
    · refine ⟨Complex.I • x, U.smul_mem _ hx, smul_ne_zero Complex.I_ne_zero hne, ?_,
        fun i ↦ ?_⟩
      · rw [map_smulₛₗ,Complex.conj_I,← neg_eq_iff_add_eq_zero.mpr hp,neg_smul_neg]
      · rw [← project,map_smul,project,hz,smul_zero]
    · refine ⟨x+C.J x, U.add_mem hx (hu x hx),hp,?_,fun i ↦ ?_⟩
      · rw [map_add,C.J_sq,he,one_smul,add_comm]
      · rw [← project,map_add,project,project,hz,zero_add,ClassicalSpace.h,← C.comm,C.B_J]
        simpa only [ClassicalSpace.h,hf,map_zero] using congrArg (starRingEnd ℂ) (hz i)
  obtain ⟨y,hy,hne,hj,hz⟩ := hy
  obtain ⟨c,hc⟩ := normalize hne C
  refine ⟨(c:ℂ) • y,U.smul_mem _ hy,?_,hc,fun i ↦ ?_⟩
  · rw [map_smulₛₗ,Complex.conj_ofReal,hj]
  · rw [← project,map_smul,project,hz,smul_zero]
end RealBasis

end BMSZ.Counting.RealMatrix.Regular
