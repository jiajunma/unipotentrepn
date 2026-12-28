import CombUnipotent.Theory.WavefrontColumnRow
import CombUnipotent.Analysis.IntegralFockBaire

/-! # Finite matrix coefficients give a finite orbit span -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

open Analysis.QuotientDual

variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SeparatingDual ℂ X] {K : Subgroup G}
    (π : G →* (X →L[ℂ] X)) {S : Submodule ℂ (K → ℂ)} [FiniteDimensional ℂ S]

theorem orbit {x : X} (h : ∀ L : X →L[ℂ] ℂ, (fun k : K ↦ L (π k.val x)) ∈ S) :
    FiniteOrbit K.subtype π x := by
  let E (k : K) : (K → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj k
  obtain ⟨J,t,s,b,_,e⟩ := interpolate E (fun _ h ↦ funext h) S
  let v (i : J) := π (s i).val x
  let Z := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ Z := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  apply Submodule.finiteDimensional_of_le (S₂ := Z)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  have he : π k.val x = ∑ i, b i k • v i := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have he' := congrFun (e _ (h L)) k
    simpa only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,mul_comm,v,E,
      LinearMap.proj_apply] using he'
  change π k.val x ∈ Z
  rw [he]
  exact Z.sum_mem fun i _ ↦ Z.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
