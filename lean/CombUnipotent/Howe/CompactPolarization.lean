import CombUnipotent.Howe.CompactSurjection
import CombUnipotent.Analysis.IntegralTenSumSignature

/-!
# An exact size criterion for a surjection in the polarization

Negative phase on the Hom space means that the map exchanges
the two graded pieces. A surjection therefore exists precisely
under the two opposite signature inequalities.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module Complex
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} (h : C.IsHoweDual D)

include h in
theorem polarized_iff_anticommutes (T : V →ₗ[ℂ] W) :
    T ∈ C.polarization D ↔ ∀ x, D.S (T x) = - T (C.S x) := by
  rw [mem_polarization_iff_eigen]
  constructor
  · intro e x
    have he := DFunLike.congr_fun e (C.S x)
    rw [homL_apply_grading _ _ h,C.S_sq,LinearMap.smul_apply,neg_smul,← smul_neg] at he
    exact smul_right_injective W I_ne_zero he
  intro e
  ext x
  rw [homL_apply_grading _ _ h,e,C.S_sq,LinearMap.smul_apply,neg_smul,smul_neg]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem onto_of_dimension (h : finrank ℂ W ≤ finrank ℂ V) :
    ∃ T : V →ₗ[ℂ] W, Function.Surjective T := by
  obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp h
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨p,fun x ↦ ⟨i x,DFunLike.congr_fun hp x⟩⟩

include h

omit [FiniteDimensional ℂ W] in
theorem polarized_rank {T : V →ₗ[ℂ] W} (ht : T ∈ C.polarization D)
    (hs : Function.Surjective T) (a : ℂ) (ha : a * a = 1) :
    finrank ℂ (Module.End.eigenspace D.S a) ≤
      finrank ℂ (Module.End.eigenspace C.S (-a)) := by
  have he := (polarized_iff_anticommutes h T).mp ht
  have hin : Module.End.eigenspace D.S a ≤ (Module.End.eigenspace C.S (-a)).map T := by
    intro y hy
    rw [Module.End.mem_eigenspace_iff] at hy
    obtain ⟨x,rfl⟩ := hs y
    refine ⟨(2 : ℂ)⁻¹ • (x - a • C.S x),?_,?_⟩
    · apply Module.End.mem_eigenspace_iff.mpr
      rw [map_smul,map_sub,map_smul,C.S_sq,
        smul_comm (-a) (2 : ℂ)⁻¹,neg_smul,smul_sub a x,smul_smul a a,ha,one_smul,neg_sub]
    rw [he] at hy
    rw [map_smul,map_sub,map_smul,neg_eq_iff_eq_neg.mp hy,smul_neg,smul_smul,ha,one_smul,
      sub_neg_eq_add,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  exact (Submodule.finrank_mono hin).trans (Submodule.finrank_map_le _ _)

theorem polarization_surjective_iff :
    (∃ T ∈ C.polarization D, Function.Surjective T) ↔
      D.gradingSignature.1 ≤ C.gradingSignature.2 ∧
      D.gradingSignature.2 ≤ C.gradingSignature.1 := by
  constructor
  · rintro ⟨T,ht,hs⟩
    refine ⟨polarized_rank h ht hs 1 (one_mul _),?_⟩
    exact (polarized_rank h ht hs (-1) (by norm_num)).trans_eq
      (congrArg (fun a ↦ finrank ℂ (Module.End.eigenspace C.S a)) (neg_neg 1))
  rintro ⟨hp,hm⟩
  obtain ⟨f,hf⟩ := onto_of_dimension (V := Module.End.eigenspace C.S 1)
    (W := Module.End.eigenspace D.S (-1)) hm
  obtain ⟨g,hg⟩ := onto_of_dimension (V := Module.End.eigenspace C.S (-1))
    (W := Module.End.eigenspace D.S 1) hp
  let T := LinearMap.ofIsCompl C.grading_isCompl
    ((Module.End.eigenspace D.S (-1)).subtype.comp f)
    ((Module.End.eigenspace D.S 1).subtype.comp g)
  have ep (u : Module.End.eigenspace C.S 1) : T u = f u :=
    LinearMap.ofIsCompl_apply_left _ _
  have em (v : Module.End.eigenspace C.S (-1)) : T v = g v :=
    LinearMap.ofIsCompl_apply_right _ _
  refine ⟨T,(polarized_iff_anticommutes h T).mpr ?_,?_⟩
  · intro x
    obtain ⟨u,v,hu,hv,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
      C.grading_isCompl.codisjoint x
    have eu := (Module.End.mem_eigenspace_iff.mp hu).trans (one_smul _ _)
    have ev := (Module.End.mem_eigenspace_iff.mp hv).trans (neg_one_smul _ _)
    rw [map_add,map_add,map_add,eu,ev,map_add,map_neg,ep ⟨u,hu⟩,em ⟨v,hv⟩,
      Module.End.mem_eigenspace_iff.mp (f ⟨u,hu⟩).prop,
      Module.End.mem_eigenspace_iff.mp (g ⟨v,hv⟩).prop,neg_one_smul,one_smul,neg_add,neg_neg]
  intro y
  obtain ⟨u,v,hu,hv,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    D.grading_isCompl.codisjoint y
  obtain ⟨a,ha⟩ := hg ⟨u,hu⟩
  obtain ⟨b,hb⟩ := hf ⟨v,hv⟩
  exact ⟨a.val+b.val,by rw [map_add,em,ep,ha,hb]⟩

end BMSZ.ClassicalSpace
