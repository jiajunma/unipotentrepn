import CombUnipotent.Orbit.PrescribedKernel
import CombUnipotent.Orbit.StandardString

/-!
# Recovering the prescribed sign for an induced diagram

Only one of the two new row lengths has to be tested. At length one
we use the remaining part of the original kernel. At length two we
lift vectors from the model of the corner form through ker S.
-/

noncomputable section

namespace BMSZ.Orbit

open Module LinearMap ClassicalSpace Analysis SYD

theorem SYD.choices_antichain {s : Kind} {k : ℕ} {E : SYD} {c z : Signs}
    (hc : c ∈ choices s k E) (hz : z ∈ choices s k E) (he : c ≤ z) : c = z := by
  have h₁ := he.1
  have h₂ := he.2
  dsimp only [choices] at hc hz
  split_ifs at hc hz <;> simp only [Finset.mem_singleton,mem_splits] at hc hz
  all_goals first | exact hc.trans hz.symm | exact Prod.ext (by omega) (by omega)

namespace Parabolic.WittBlock

variable {U V W M : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ M]
  {P : Parabolic U V W} {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {o : Bool} {H : ClassicalSpace (U × V × W)} {s : Kind} {l : ℕ}
  (h : P.WittBlock C D o H) {z : Signs}

theorem read_of_indices (hs : RowType C s 0) (he : P.N^l = 0) (hp : 0 < finrank ℂ U)
    (hz : z ∈ choices s (finrank ℂ U) (h.source.read l))
    (hb : (rows (h.source.read l) ≤ finrank ℂ U → oddFree s = false → z ≤ h.target.pair 1) ∧
      (¬ rows (h.source.read l) ≤ finrank ℂ U → oddFree s → z ≤ h.target.pair 0)) :
    point (h.target.read (l+2)) = point (term s (finrank ℂ U) (h.source.read l) z) := by
  obtain ⟨c,⟨hc,hh⟩,_⟩ := h.induction hs he hp
  have ht := (point_eq.mp hh _).trans (term_value _ _ _ _)
  rw [h.target.read_value (nilpotence_bound he)] at ht
  suffices hzc : z = c by rwa [hzc]
  by_cases hk : rows (h.source.read l) ≤ finrank ℂ U
  · rw [ite_eq_left hk] at ht
    cases ho : oddFree s with
    | true => simp [choices,hk,ho] at hz hc; exact hz.trans hc.symm
    | false => exact choices_antichain hz hc (ht ▸ hb.1 hk ho)
  · rw [ite_eq_right hk] at ht
    cases ho : oddFree s with
    | false => simp [choices,hk,ho] at hz hc; exact hz.trans hc.symm
    | true => exact choices_antichain hz hc (ht ▸ hb.2 hk ho)

theorem residual_lower :
    (h.source.form 0).indices P.residual ≤ h.target.pair 0 := by
  have hm (x : V) (hx : x ∈ P.residual) :
      inclusion U V W x ∈ ker (P.block^(0+1)) := by
    simp [mem_ker,mem_ker.mp hx.1,mem_ker.mp hx.2]
  have hv (x : V) (_ : x ∈ P.residual) :
      (h.source.form 0).val x = (h.target.form 0).val (inclusion U V W x) := by
    simp only [Hermitian.val,RealElement.form_apply,primitive_zero,h.inclusion_form]
  exact ⟨Hermitian.monotone 1 _ hm hv,Hermitian.monotone (-1) _ hm hv⟩

/-- A surjective pullback on ker S allows a section for computing indices.
The normalization of the length-two primitive form is included here. -/
theorem corner_lower (Z : WittData C D H) {Y : ClassicalSpace M} {f : W →ₗ[ℂ] M}
    (hd : Y.d = -C.d) (hf : Intertwines Z.right Y.J f) (hm : (ker P.S).map f = ⊤)
    (he : ∀ x y, D (P.T x) y = Y.B (f x) (f y)) :
    Y.gradingSignature ≤ h.target.pair 1 := by
  have hr : range (f.domRestrict (ker P.S)) = ⊤ := by
    rwa [LinearMap.range_domRestrict]
  obtain ⟨g,hg⟩ := (f.domRestrict (ker P.S)).exists_rightInverse_of_surjective hr
  have hfg (v : M) : f (g v) = v := LinearMap.congr_fun hg v
  let t := ((inr ℂ U (V × W)).comp (inr ℂ V W)).comp ((ker P.S).subtype.comp g)
  have ht (x : M) : t x = (0,0,(g x).val) := rfl
  have hk (x : M) (_ : x ∈ (⊤ : Submodule ℂ M)) : t x ∈ ker (P.block^(1+1)) := by
    simp [mem_ker,ht,pow_two,Module.End.mul_eq_comp,mem_ker.mp (g x).property]
  have hφ : primitiveFactor H.d 1 = phase Y.d := by
    norm_num [primitiveFactor,Z.dot,hd]
  have hv (x : M) (_ : x ∈ (⊤ : Submodule ℂ M)) :
      ((zero_real Y).form 0).val x = (h.target.form 1).val (t x) := by
    simp [Hermitian.val,RealElement.form_apply,primitive,show primitiveFactor Y.d 0 = phase Y.d by simp [primitiveFactor],
      hφ,ht,Z.form,Z.action,witt,he,← hf (g x),hfg]
  rw [← (zero_real Y).total_zero]
  exact ⟨Hermitian.monotone 1 _ hk hv,Hermitian.monotone (-1) _ hk hv⟩

end Parabolic.WittBlock
end BMSZ.Orbit
