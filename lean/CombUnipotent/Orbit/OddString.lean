import CombUnipotent.Orbit.StringCentralizer
import CombUnipotent.Orbit.EvenRows
import CombUnipotent.Orbit.FlagReflection

/-! # A determinant minus one centralizer element on an odd string -/

noncomputable section

namespace BMSZ.Orbit.StringFamily
open Module LinearMap ClassicalSpace SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {l : ℕ} (A : StringFamily C l)

theorem dimension (i : Fin l) :
    finrank ℂ (A.M i).V + column A.X (i.val+1) = column A.X i.val := by
  have hp := A.element.pair_size i.val
  rw [← A.element.read_value A.nilpotent,A.read,value,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp),List.getElem_ofFn] at hp
  rw [← (A.M i).space.gradingSignature_sum]
  exact hp

theorem extend_factor (i : Fin l) {f : (A.M i).V ≃ₗ[ℂ] (A.M i).V}
    (hf : f ∈ (A.M i).space.realGroup) :
    ∃ g ∈ realCentralizer A.family.space A.X,
      LinearMap.det g.toLinearMap = (LinearMap.det f.toLinearMap)^(i.val+1) := by
  let g : A.Factors := Function.update (fun _ ↦ 1) i f
  have hi : g i = f := Function.update_self _ _ _
  have hj (j : Fin l) (hn : j ≠ i) : g j = 1 := Function.update_of_ne hn _ _
  have hg (j) : g j ∈ (A.M j).space.realGroup := by
    by_cases hn : j = i
    · subst j; rwa [hi]
    rw [hj j hn]; exact Subgroup.one_mem _
  refine ⟨_,A.centralizes hg,?_⟩
  rw [det_action,Finset.prod_eq_single_of_mem i (Finset.mem_univ _),hi]
  intro j _ hn
  rw [hj j hn]
  change (LinearMap.det (LinearMap.id : Module.End ℂ (A.M j).V)) ^ (j.val+1) = _
  rw [det_id,one_pow]

theorem negative (he : C.ε = 1) (hd : C.d = 1) (i : Fin l) (hi : Even i.val)
    (hm : 0 < finrank ℂ (A.M i).V) :
    ∃ g ∈ realCentralizer A.family.space A.X, LinearMap.det g.toLinearMap = -1 := by
  have hs : (A.M i).space.d = 1 := by rw [← A.d,hd,hi.neg_one_pow,mul_one]
  have ha : (A.M i).space.ε = 1 := by
    have he' := A.square i
    rwa [he,hd,hs,mul_one,mul_one,eq_comm] at he'
  obtain ⟨x,hx,hb⟩ := real_anisotropic ha hs hm
  have hf := line_centralizes ha (zero_real (A.M i).space).skew
    (show (0 : Module.End ℂ (A.M i).V) x = 0 from rfl) hx hb
  obtain ⟨g,hg,ht⟩ := A.extend_factor i hf.1
  refine ⟨g,hg,ht.trans ?_⟩
  change LinearMap.det (lineReflection (A.M i).space x) ^ (i.val+1) = _
  rw [det_lineReflection hb,pow_succ,hi.neg_one_pow,one_mul]

theorem negative_of_odd {xs : DualPart} (he : C.ε = 1) (hd : C.d = 1)
    (hc : HasColumns A.X xs) (hn : ¬EvenRows xs) :
    ∃ g ∈ realCentralizer A.family.space A.X, LinearMap.det g.toLinearMap = -1 := by
  obtain ⟨i,hi,hr⟩ := odd_row hn hc A.nilpotent
  exact A.negative he hd i hi (by have := A.dimension i; omega)

end BMSZ.Orbit.StringFamily
