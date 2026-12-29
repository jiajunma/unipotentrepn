import CombUnipotent.Theory.WavefrontColumnSampling
import CombUnipotent.Theory.WavefrontColumnProfiles

/-! # Finite separation of an intertwiner image -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open WavefrontRow.Incidence.Germs.Column
open MeasureTheory Filter Topology
open scoped Classical

/-- A missing element in a finite-dimensional image is detected by
a finite linear combination of the original scalar evaluations. -/
theorem finite_separation {I A : Type} [AddCommGroup A] [Module ℂ A]
    (L : I → A →ₗ[ℂ] ℂ) (hL : ∀ a, (∀ i, L i a = 0) → a = 0)
    (P : Submodule ℂ A) [FiniteDimensional ℂ P] {p : A} (hp : p ∉ P) :
    ∃ (J : Type) (_ : Fintype J) (s : J → I) (u : J → ℂ),
      (∑ j, u j * L (s j) p) = 1 ∧
      ∀ v ∈ P, (∑ j, u j * L (s j) v) = 0 := by
  have hn : P.mkQ p ≠ 0 := by
    rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  let W := P ⊔ Submodule.span ℂ {p}
  obtain ⟨J,hJ,s,v,_,hv⟩ := interpolate L hL W
  let l := f.comp P.mkQ
  have h (x : A) (hx : x ∈ W) :
      (∑ j, l (v j) * L (s j) x) = l x := by
    conv_rhs => rw [hv x hx, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨J,hJ,s,fun j ↦ l (v j),?_,?_⟩
  · exact (h p ((show Submodule.span ℂ {p} ≤ W from le_sup_right) (Submodule.subset_span (Set.mem_singleton p)))).trans hf
  · intro x hx
    rw [h x ((show P ≤ W from le_sup_left) hx)]
    change f (P.mkQ x) = 0
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero P).mpr hx,map_zero]

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℂ V]

/-- Sample a coefficient map at a test vector against a continuous
linear functional on the original source. -/
def coefficientSample (i : V × (E →L[ℂ] ℂ)) : (V →ₗ[ℂ] E) →ₗ[ℂ] ℂ :=
  { toFun a := i.2 (a i.1)
    map_add' _ _ := map_add _ _ _
    map_smul' _ _ := map_smul _ _ _ }

theorem coefficientSample_detects [SeparatingDual ℂ E] (a : V →ₗ[ℂ] E)
    (h : ∀ i : V × (E →L[ℂ] ℂ), coefficientSample i a = 0) :
    a = 0 := by
  ext v
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  rw [LinearMap.zero_apply,map_zero]
  exact h (v,l)

end BMSZ.Theory.LeviExtension
