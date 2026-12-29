import CombUnipotent.Howe.Chains
import CombUnipotent.Analysis.NativeFullAdmissible

/-!
# Smooth objects on a compact classical cover

All smooth objects of finite length are finite-dimensional. This
uses the dense subspace of vectors with finite-dimensional orbit
span and the ascending condition on closed invariant subspaces.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual StarExact.Decay
open scoped Classical ComplexConjugate

variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
variable {d : A.CoverData} (a : CasselmanWallach d π)

include a in
theorem CasselmanWallach.all_dense [CompactSpace A.G] :
    Dense (finiteSpace (MonoidHom.id A.G) π : Set E) := by
  have := A.native.inv A.dg
  have : A.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self A.dg]; infer_instance
  have := a.poly
  have := a.count
  have := a.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have h (x) : Continuous fun g : A.G ↦ π g⁻¹ x := (a.strong x).comp continuous_inv
  exact finite_dense (dk := A.dg) h (accepts_compact h)

variable {G : Type} [Group G] {ρ : G →* (E →L[ℂ] E)}

theorem orbit_closed_finite [T2Space E] [ContinuousSMul ℂ E] (h : ACC ρ) :
    ∃ M : Invariant ρ, FiniteDimensional ℂ M.val ∧ finiteSpace (MonoidHom.id G) ρ ≤ M.val := by
  let Z : Invariant ρ := ⟨⊥,isClosed_singleton,fun _ x hx ↦ by
    rw [show x = 0 from hx,map_zero]; exact Submodule.zero_mem _⟩
  obtain ⟨M,hM,hm⟩ := h.has_min {M | FiniteDimensional ℂ M.val}
    ⟨Z,inferInstanceAs (FiniteDimensional ℂ (⊥ : Submodule ℂ E))⟩
  have : FiniteDimensional ℂ M.val := hM
  refine ⟨M,this,fun x hx ↦ ?_⟩
  let U := Submodule.span ℂ (Set.range fun g ↦ ρ g x)
  have : FiniteDimensional ℂ U := hx
  have hu (g : G) : U ≤ U.comap (ρ g).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨g*k,by change ρ (g*k) x = _;rw [map_mul];rfl⟩
  let N : Invariant ρ := ⟨M.val ⊔ U,Submodule.isClosed_of_finiteDimensional _,by
    intro g y hy
    obtain ⟨u,hu',v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add]
    exact Submodule.add_mem_sup (M.prop.2 g _ hu') (hu g hv)⟩
  have e := (show M ≤ N from (le_sup_left : M.val ≤ M.val ⊔ U)).eq_or_lt.resolve_right
    (hm N (inferInstanceAs (FiniteDimensional ℂ ↥(M.val ⊔ U))))
  have hx' : x ∈ U := Submodule.subset_span ⟨1,by change ρ 1 x = _;rw [map_one];rfl⟩
  rw [e]
  exact (show U ≤ N.val from (le_sup_right : U ≤ M.val ⊔ U)) hx'

include a in
theorem CasselmanWallach.compact_finite [CompactSpace A.G] : FiniteDimensional ℂ E := by
  have := a.separated
  have := a.poly
  obtain ⟨M,hm,h⟩ := orbit_closed_finite a.chains.1
  refine FiniteDimensional.of_surjective M.val.subtype (fun x ↦ ?_)
  exact ⟨⟨x,closure_minimal (show (finiteSpace (MonoidHom.id A.G) π : Set E) ⊆ M.val from h)
    M.prop.1 (a.all_dense x)⟩,rfl⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
