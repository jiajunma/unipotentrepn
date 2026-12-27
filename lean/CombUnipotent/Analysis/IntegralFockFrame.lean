import CombUnipotent.Analysis.IntegralFockRealLines
import CombUnipotent.Analysis.CartanLieReality

/-! # Real basis vectors and the linear map from trace coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset ClassicalSpace Polar.Lie
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V}

abbrev Index (C : ClassicalSpace V) := Fin (finrank ℂ C.p)

omit [FiniteDimensional ℂ V] in
private theorem replace_real (S : Submodule ℂ C.p) {A : C.p} (h : A ∉ S) :
    ∃ Y ∉ S, C.IsReal Y.val := by
  have hc : C.sigma A.val ∈ C.p := by
    obtain ⟨ha,ht⟩ := C.mem_p.mp A.prop
    refine C.mem_p.mpr ⟨C.sigma_mem_g ha,?_⟩
    rw [← C.sigma_theta,ht,← neg_one_smul ℂ A.val,C.sigma_smul]
    simp
  let B : C.p := ⟨C.sigma A.val,hc⟩
  by_cases hx : A + B ∈ S
  · have hy : Complex.I • (A-B) ∉ S := by
      intro hy
      have h₁ := (S.smul_mem_iff Complex.I_ne_zero).mp hy
      apply h
      apply (S.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
      convert S.add_mem hx h₁ using 1
      rw [two_smul]
      abel
    refine ⟨_,hy,(C.sigma_eq_iff _).mp ?_⟩
    change C.sigma (Complex.I • (A.val - C.sigma A.val)) = _
    rw [C.sigma_smul,sigma_sub,C.sigma_sq,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
    rfl
  refine ⟨_,hx,(C.sigma_eq_iff _).mp ?_⟩
  change C.sigma (A.val + C.sigma A.val) = _
  rw [sigma_add,C.sigma_sq,add_comm]
  rfl

private theorem part_real (C : ClassicalSpace V) (s : Finset (Index C)) :
    ∃ v : Index C → C.p, LinearIndependent ℂ v ∧ ∀ i ∈ s, C.IsReal (v i).val := by
  induction s using Finset.induction_on with
  | empty => exact ⟨finBasis ℂ C.p,(finBasis ℂ C.p).linearIndependent,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,r⟩ := ih
    have hn : v i ∉ others v i := hv.notMem_span_image (by simp)
    obtain ⟨w,hw,he⟩ := replace_real _ hn
    refine ⟨Function.update v i w,Polar.Lie.replace hv hw,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · rw [Function.update_self]; exact he
    rw [Function.update_of_ne (show j ≠ i from fun he ↦ hi (he ▸ h'))]
    exact r _ h'

def vectors (C : ClassicalSpace V) : Module.Basis (Index C) ℂ C.p :=
  Module.Basis.mk (part_real C univ).choose_spec.1
    ((part_real C univ).choose_spec.1.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge

theorem vectors_real (i : Index C) : C.IsReal (vectors C i).val := by
  rw [vectors,Module.Basis.mk_apply]
  exact (part_real C univ).choose_spec.2 i (mem_univ _)

def noncompactVector (i : Index C) : noncompact C :=
  ⟨(vectors C i).val,⟨(vectors C i).prop.1,vectors_real i⟩,(C.mem_p.mp (vectors C i).prop).2⟩

def traceMap (C : ClassicalSpace V) : Coordinate V →ₗ[ℂ] C.p :=
  (Fock.pairing C).toDual (pairing_nondegenerate C) |>.symm.toLinearMap.comp
    ((LinearMap.llcomp ℂ _ _ _).flip C.p.subtype)

def coefficients (C : ClassicalSpace V) : Coordinate V →ₗ[ℂ] Index C → ℂ :=
  (vectors C).equivFun.toLinearMap.comp (traceMap C)

theorem coefficients_sum (z : Coordinate V) :
    ∑ i, coefficients C z i • (vectors C i).val = (traceDirection C z).val := by
  have h : coefficients C z = ((vectors C).repr (traceDirection C z) : Index C → ℂ) :=
    (vectors C).equivFun_apply (traceDirection C z)
  rw [h]
  simpa only [map_sum,map_smul,Submodule.subtype_apply] using congrArg C.p.subtype
    ((vectors C).sum_repr (traceDirection C z))

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
