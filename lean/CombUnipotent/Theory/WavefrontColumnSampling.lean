import CombUnipotent.Theory.WavefrontColumnIdentity

/-! # Finite interpolation by any separating family of tests -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {X I : Type} [AddCommGroup X] [Module ℂ X]

theorem interpolate (L : I → X →ₗ[ℂ] ℂ)
    (hL : ∀ x, (∀ i, L i x = 0) → x = 0) (S : Submodule ℂ X)
    [FiniteDimensional ℂ S] :
    ∃ (J : Type) (_ : Fintype J) (s : J → I) (v : J → X),
      (∀ j, v j ∈ S) ∧ ∀ x ∈ S, x = ∑ j, L (s j) x • v j := by
  by_cases h : S = ⊥
  · subst S
    exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,(fun j ↦ nomatch j),fun x hx ↦ by simpa using hx⟩
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (hL x) hn)
  let w := (L i x)⁻¹ • x
  have hw : w ∈ S := S.smul_mem _ hx
  have hi' : L i w = 1 := by simp [w,hi]
  let T := S ⊓ LinearMap.ker (L i)
  have ht : T < S := lt_of_le_not_ge inf_le_left fun he ↦ hi (he hx).2
  have : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le ht.le
  obtain ⟨J,t,s,v,hv,e⟩ := interpolate L hL T
  let z := w - ∑ j, L (s j) w • v j
  refine ⟨Option J,inferInstance,fun a ↦ a.elim i s,fun a ↦ a.elim z v,?_,?_⟩
  · rintro (_|j)
    · exact S.sub_mem hw (S.sum_mem fun j _ ↦ S.smul_mem _ (hv j).1)
    exact (hv j).1
  intro y hy
  have ey := e (y - L i y • w)
    ⟨S.sub_mem hy (S.smul_mem _ hw),by simp [LinearMap.mem_ker,hi']⟩
  simp only [map_sub,map_smul,smul_eq_mul,sub_smul,mul_smul,Finset.sum_sub_distrib,
    ← Finset.smul_sum] at ey
  rw [Fintype.sum_option]
  change y = L i y • (w - ∑ j, L (s j) w • v j) + ∑ j, L (s j) y • v j
  rw [smul_sub]
  apply (sub_add_cancel y (L i y • w)).symm.trans
  rw [ey]
  abel
termination_by Module.finrank ℂ S
decreasing_by exact Submodule.finrank_lt_finrank_of_lt ht

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
