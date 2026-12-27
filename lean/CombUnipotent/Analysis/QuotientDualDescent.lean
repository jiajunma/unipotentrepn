import CombUnipotent.Analysis.QuotientDualGenerated

/-! # Admissibility and Schwartz generation pass through surjective intertwiners -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory Topology

variable {H K U W : Type*} [Group H] [Group K]
  [TopologicalSpace H] [MeasurableSpace H] {dg : Measure H}
  [TopologicalSpace K] [MeasurableSpace K] {dk : Measure K}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {σ : H →* (U →L[ℂ] U)} {ρ : H →* (W →L[ℂ] W)}
  {i : K →* H} {r : H → ℝ}
  (T : U →L[ℂ] W) (ht : Function.Surjective T) (he : ∀ g u, T (σ g u) = ρ g (T u))

omit [TopologicalSpace H] [MeasurableSpace H] [TopologicalSpace K] [MeasurableSpace K] in
include he in
theorem FiniteOrbit.map {u} (h : FiniteOrbit i σ u) : FiniteOrbit i ρ (T u) := by
  let S := Submodule.span ℂ (Set.range fun k ↦ σ (i k) u)
  have : FiniteDimensional ℂ S := h
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (T.toLinearMap.comp S.subtype))
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨⟨σ (i k) u,Submodule.subset_span (Set.mem_range_self k)⟩,he _ _⟩

omit [TopologicalSpace H] [MeasurableSpace H] in
include he ht in
theorem Admissible.descend (h : Admissible dk i σ) : Admissible dk i ρ := by
  intro f hc hf
  obtain ⟨S,hS,hs⟩ := h f hc hf
  let A := T.toLinearMap.comp S.subtype
  refine ⟨LinearMap.range A,A.finiteDimensional_range,fun w ↦ ?_⟩
  obtain ⟨u,rfl⟩ := ht w
  obtain ⟨v,hv,he'⟩ := hs u
  refine ⟨T v,⟨⟨v,hv⟩,rfl⟩,fun P ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply,he] using he' (P.comp T)

omit [TopologicalSpace K] [MeasurableSpace K] in
include he ht in
theorem SchwartzGenerated.descend (a : SchwartzGenerated dg r i σ) :
    SchwartzGenerated dg r i ρ := by
  constructor
  · intro w
    obtain ⟨u,rfl⟩ := ht w
    simp_rw [← he]
    exact T.continuous.comp (a.strong u)
  · intro w p hp
    obtain ⟨u,rfl⟩ := ht w
    obtain ⟨n,C,hC⟩ := a.moderate u (p.comp T.toLinearMap) (hp.comp T.continuous)
    refine ⟨n,C,fun g ↦ ?_⟩
    rw [← he]
    exact hC g
  · intro w
    obtain ⟨u,rfl⟩ := ht w
    obtain ⟨n,f,v,hf,hv,hu⟩ := a.generate u
    refine ⟨n,f,fun k ↦ T (v k),hf,fun k ↦ FiniteOrbit.map T he (hv k),fun L ↦ ?_⟩
    simpa only [ContinuousLinearMap.comp_apply,he] using hu (L.comp T)

end BMSZ.Analysis.QuotientDual

namespace BMSZ.Analysis.MatrixIntegral
open MeasureTheory Topology
variable {E F U V : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {dg : Measure G} {A : G → Pairing E U} {B : G → Pairing F V}
  {P : Seminorm ℂ (CompletedTensor E F)} {Q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral dg A B P Q C)

/-- The opposite Hausdorff coinvariant quotient in Proposition 6.12. -/
theorem right_coinvariant_quotient [dg.IsMulLeftInvariant]
    (ρ : G → U →L[ℂ] U) (σ : G → V →L[ℂ] V)
    (hρ : ∀ g h x u, A g x (ρ h u) = A (h⁻¹ * g) x u)
    (hσ : ∀ g h y v, B g y (σ h v) = B (h⁻¹ * g) y v) :
    let R := relations fun g ↦ CompletedTensor.map (ρ g) (σ g)
    ∃ f : (CompletedTensor U V ⧸ R) →L[ℂ] (CompletedTensor U V ⧸ I.form.flip.ker),
      IsQuotientMap f ∧ IsOpenMap f ∧ ∀ x, f (R.mkQ x) = I.form.flip.ker.mkQ x :=
  quotient_projection (coinvariant_kernel I.form.flip
    (I.continuous_form.comp continuous_swap) _ (fun h z w ↦ I.right_invariant ρ σ hρ hσ h w z))

end BMSZ.Analysis.MatrixIntegral
