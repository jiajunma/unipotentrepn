import CombUnipotent.Analysis.OpenCellCompactRestrict

/-! # Finite multiplicity in compact induction from one fibre -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {K L : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [MeasurableSpace L] [OpensMeasurableSpace L] [CompactSpace L]
  {dl : Measure L} [IsFiniteMeasure dl] [dl.IsOpenPosMeasure]
  {S : Submodule ℂ (K → ℂ)} [FiniteDimensional ℂ S]
  {j : L →* K}
variable {H G U D : Type*} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D] [IsTopologicalAddGroup D]
  {σ : G → U →L[ℂ] U} {π : H →* (D →L[ℂ] D)}
  {i₁ : L →* G} {i₂ : K →* H} {ev : D →ₗ[ℂ] U}

/-- Compact evaluation at one flag. -/
def FiberLaw (ev : D →ₗ[ℂ] U) (j : L →* K) (i₁ : L →* G)
    (i₂ : K →* H) (σ : G → U →L[ℂ] U) (π : H →* (D →L[ℂ] D)) : Prop :=
  ∀ l x, ev (π (i₂ (j l)) x) = σ (i₁ l) (ev x)

variable [SeparatingDual ℂ U]

omit [IsTopologicalGroup L] [IsTopologicalAddGroup U] in
theorem FiberLaw.finite_values (e : FiberLaw ev j i₁ i₂ σ π)
    (hj : Continuous j) (h : Admissible dl i₁ σ)
    (hs : ∀ x ∈ S, Continuous x)
    (hr : ∀ a f, f ∈ S → (fun k ↦ f (k*a)) ∈ S) (x : S) :
    ∃ R : Submodule ℂ U, FiniteDimensional ℂ R ∧
      ∀ T : homSpace i₂ π S, ev (T.val x) ∈ R := by
  obtain ⟨κ,hc,hf,hκ⟩ := restrict_kernel hr dl hj hs x
  obtain ⟨R,hR,hr'⟩ := h κ hc hf
  refine ⟨R,hR,fun T ↦ ?_⟩
  obtain ⟨v,hv,he⟩ := hr' (ev (T.val x))
  suffices h' : ev (T.val x) = v from h'.symm ▸ hv
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [he L]
  refine (hκ ((L.toLinearMap.comp ev).comp T.val)).trans ?_
  apply integral_congr_ae
  filter_upwards with k
  change κ k * L (ev (T.val (rotate hr (j k)⁻¹ x))) = _
  rw [T.property (j k)⁻¹ x _ (fun _ ↦ rfl),← map_inv j,e,map_inv]

omit [IsTopologicalGroup L] [IsTopologicalAddGroup U] in
theorem FiberLaw.finite (e : FiberLaw ev j i₁ i₂ σ π)
    (hj : Continuous j) (h : Admissible dl i₁ σ)
    (hd : ∀ u, (∀ k, ev (π (i₂ k) u) = 0) → u = 0) :
    QuotientDual.FiniteMultiplicity i₂ π := by
  intro S hS hs hr
  let B := Module.finBasis ℂ S
  choose R hR hT using fun l ↦ e.finite_values hj h hs hr (B l)
  have : ∀ l, FiniteDimensional ℂ (R l) := hR
  let Z : homSpace i₂ π S →ₗ[ℂ] (∀ l, R l) := {
    toFun T l := ⟨ev (T.val (B l)),hT l T⟩
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  apply Module.Finite.of_injective Z
  apply (injective_iff_map_eq_zero _).mpr
  intro T hz
  have ht : ev.comp T.val = 0 := by
    apply B.ext
    intro l
    exact congrArg Subtype.val (congrFun hz l)
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply hd
  intro k
  rw [← T.property k x (rotate hr k x) (fun _ ↦ rfl)]
  exact LinearMap.congr_fun ht _

end Compact
end BMSZ.Analysis.OpenCell
