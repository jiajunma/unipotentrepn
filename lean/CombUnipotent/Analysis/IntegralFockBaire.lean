import CombUnipotent.Analysis.IntegralTenIrreducible

/-! # Baire category and compact multiplicities of a filtered representation -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open Module MeasureTheory Topology
open scoped Classical

variable {G K I X : Type*} [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] {i : K →* G} {π : G →* (X →L[ℂ] X)}

/-- Countably many finite spaces suffice to contain all compact finite vectors.
The spaces need not be stable or nested. -/
def CountableTypes (i : K →* G) (π : G →* (X →L[ℂ] X)) : Prop :=
  ∃ U : ℕ → Submodule ℂ X, (∀ n, FiniteDimensional ℂ (U n)) ∧
    ∀ x, FiniteOrbit i π x → ∃ n, x ∈ U n

variable [ContinuousSMul ℂ X] [T2Space X] [FirstCountableTopology X] [Fintype I]
  (hc : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _))

omit [ContinuousSMul ℂ X] [T2Space X] in
include hc in
private theorem tuple_baire (Y : Submodule ℂ (I → X)) (hY : IsClosed (Y : Set (I → X))) :
    BaireSpace Y := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have : FirstCountableTopology Y := Topology.IsInducing.subtypeVal.firstCountableTopology
  have : IsUniformAddGroup Y := .comap Y.toAddSubgroup.subtype
  have : CompleteSpace Y := hY.isComplete.completeSpace_coe
  apply baire_of_complete
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact this

include hc in
theorem CountableTypes.finite_tuple (h : CountableTypes i π)
    (Y : Submodule ℂ (I → X)) (hY : IsClosed (Y : Set (I → X)))
    (hy : ∀ y : Y, ∀ j, FiniteOrbit i π (y.val j)) :
    FiniteDimensional ℂ Y := by
  obtain ⟨U,hU,hu⟩ := h
  have := tuple_baire hc Y hY
  have hj (j : I) : ∃ n, ∀ y : Y, y.val j ∈ U n := by
    let L := (LinearMap.proj j).comp Y.subtype
    let T := fun n ↦ (U n).comap L
    have hT (n) : IsClosed ((T n) : Set Y) :=
      (U n).isClosed_of_finiteDimensional.preimage
        ((continuous_apply j).comp continuous_subtypeVal)
    have htop : ⋃ n, (T n : Set Y) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun y ↦ Set.mem_iUnion.mpr (hu _ (hy y j))
    obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed hT htop
    have he := (T n).eq_top_of_nonempty_interior' hn
    exact ⟨n,fun y ↦ show y ∈ T n from he.symm ▸ (Submodule.mem_top : y ∈ (⊤ : Submodule ℂ Y))⟩
  choose n hn using hj
  let A : Y →ₗ[ℂ] (∀ j, U (n j)) :=
    LinearMap.pi fun j ↦ ((LinearMap.proj j).comp Y.subtype).codRestrict _ (hn j)
  exact FiniteDimensional.of_injective A fun _ _ h ↦
    Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun h j))

variable [TopologicalSpace K]

include hc in
theorem CountableTypes.finite (h : CountableTypes i π) : FiniteMultiplicity i π := by
  intro S hs _ ht
  let b := finBasis ℂ S
  let e : (Fin (finrank ℂ S) → X) ≃ₗ[ℂ] (S →ₗ[ℂ] X) := b.constr ℂ
  let Y := (homSpace i π S).comap e.toLinearMap
  have hh (f : S) : Continuous fun u ↦ e u f := by
    simp only [e,Basis.constr_apply_fintype]
    exact continuous_finsetSum _ (fun j _ ↦ continuous_const.smul (continuous_apply _))
  have hY : IsClosed (Y : Set (Fin (finrank ℂ S) → X)) := by
    change IsClosed {u | ∀ t (f g : S), (∀ k, g.val k = f.val (k*t)) → e u g = π (i t) (e u f)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun f ↦
      isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hh g) ((π (i t)).continuous.comp (hh f))
  have hy (y : Y) (j) : FiniteOrbit i π (y.val j) := by
    have he : e y.val ∈ homSpace i π S := y.prop
    apply Submodule.finiteDimensional_of_le (S₂ := (e y.val).range)
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    let f := b j
    let g : S := ⟨fun k ↦ f.val (k*t),ht _ _ f.prop⟩
    exact ⟨g,(he t f g (fun k ↦ rfl)).trans
      (congrArg (π (i t)) (b.constr_basis ℂ y.val j))⟩
  have := h.finite_tuple hc Y hY hy
  let A : homSpace i π S →ₗ[ℂ] Y :=
    (e.symm.toLinearMap.comp (homSpace i π S).subtype).codRestrict _ (fun x ↦ by
      change e (e.symm x.val) ∈ homSpace i π S
      rw [e.apply_symm_apply]; exact x.prop)
  exact FiniteDimensional.of_injective A fun _ _ h ↦
    Subtype.ext (e.symm.injective (congrArg Subtype.val h))

include hc in
theorem CountableTypes.irreducible (h : CountableTypes i π) : IrreducibleMultiplicity i π :=
  fun S hs he ht _ _ ↦ h.finite hc S hs he ht

end BMSZ.Analysis.QuotientDual

namespace BMSZ.Analysis.SectionTen.Moment.Layers.Good
open QuotientDual

variable {G K V J X : Type*} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] {i : K →* G}
  {π : G →* (X →L[ℂ] X)} [Fintype J] {P : Paths V G J} {F : Layers V X}
  (h : Good P i π F) [IsTopologicalAddGroup X]

include h in
theorem countableTypes : CountableTypes i π := ⟨F.space,h.finite,h.exhaustive⟩

include h in
theorem multiplicity [ContinuousSMul ℂ X] [T2Space X] [FirstCountableTopology X]
    [TopologicalSpace K] (hc : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _)) :
    IrreducibleMultiplicity i π := h.countableTypes.irreducible hc

end BMSZ.Analysis.SectionTen.Moment.Layers.Good
