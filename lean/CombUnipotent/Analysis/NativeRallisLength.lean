import CombUnipotent.Analysis.IntegralTenChain
import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Analysis.NativeTheta
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinarySimple

/-!
# Closed subrepresentations and quotients in the native smooth category

The chain condition is tested on compact finite vectors. The quotient topology
in the bilinear Howe theorem gives the correct Fréchet topology on every head.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open QuotientDual StarExact.Decay BMSZ.Analysis.SectionTen.Moment

namespace HarishChandra
open InductionStep

variable {G K V I E : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] {π : G →* (E →L[ℂ] E)} {i : K →* G}
  {P : Paths V G I} {D : Differential P π}

/-- A closed subspace invariant under the group is invariant under every weak
derivative along the chosen paths, even before restricting to finite vectors. -/
theorem stable_line (M : Invariant π) (j : I) {x : E} (hx : x ∈ M.val) :
    D.atLine j x ∈ M.val := by
  have := separating_quotient M.prop.1
  apply (Submodule.Quotient.mk_eq_zero M.val).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he (u : ℝ) : (L.comp M.val.mkQL) (π (P.line j u) x) = 0 := by
    have hv : M.val.mkQL (π (P.line j u) x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (M.prop.2 _ _ hx)
    exact (congrArg L hv).trans (map_zero L)
  have ht := D.deriv j x (L.comp M.val.mkQL)
  simp only [he] at ht
  rw [map_zero]
  exact ht.unique (hasDerivAt_const _ _)

def FiniteLength.part (h : FiniteLength (π := π) i D) (M : Invariant π) :
    Parts (π := π) i D :=
  ⟨M.val ⊓ finiteSpace i π,inf_le_right,
    fun k x hx ↦ ⟨M.prop.2 _ _ hx.1,h.stable.2.1 k x hx.2⟩,
    fun j x hx ↦ ⟨stable_line M j hx.1,h.stable.2.2 j x hx.2⟩⟩

end HarishChandra

namespace InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary Theory.GoodIntegral
open OscillatorChoice.Rallis
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {A : ClassicalGroup} {d : A.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}

/-- Algebraic finite length implies both chain conditions on closed submodules. -/
theorem CasselmanWallach.chains (a : CasselmanWallach d π) :
    ACC π ∧ WellFounded ((· < ·) : Invariant π → _ → Prop) := by
  obtain ⟨D,h⟩ := a.length
  have := a.poly
  have := a.count
  have := a.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have hs (x : E) : Continuous fun k ↦ π (A.native.K.subtype k)⁻¹ x :=
    (a.strong x).comp continuous_subtypeVal.inv
  have ha := accepts_compact (dk := A.dk) (i := fun k ↦ (A.native.K.subtype k)⁻¹) hs
  have hm : StrictMono h.part := by
    intro M N hmn
    refine lt_of_le_not_ge (show M.val ⊓ _ ≤ N.val ⊓ _ from inf_le_inf_right _ hmn.le) ?_
    intro he
    apply hmn.not_ge
    apply closed_span hs A.native.separates ha N M
    exact fun x hx hfin ↦ (show x ∈ (h.part M).val from he
      (show x ∈ (h.part N).val from ⟨hx,hfin⟩)).1
  exact ⟨(InvImage.wf h.part h.acc).mono (fun _ _ hlt ↦ hm hlt),
    (InvImage.wf h.part h.dcc).mono (fun _ _ hlt ↦ hm hlt)⟩

/-- The kernel quotient of an open map supplies countability and completeness. -/
theorem open_quotient_frechet {F : Type} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    [FirstCountableTopology E] [ContinuousSMul ℂ E]
    (hc : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _))
    (q : E →L[ℂ] F) (ho : IsOpenMap q) (hq : Function.Surjective q) :
    FirstCountableTopology F ∧ @CompleteSpace F (IsTopologicalAddGroup.rightUniformSpace _) := by
  let N := q.ker
  let e := q.toLinearMap.quotKerEquivOfSurjective hq
  have he : Continuous e := N.isQuotientMap_mkQ.continuous_iff.mpr q.continuous
  have hi : Continuous e.symm := (ho.isQuotientMap q.continuous hq).continuous_iff.mpr (by
    change Continuous (e.symm ∘ e ∘ N.mkQ)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact N.continuous_mkQ)
  let i : (E ⧸ N) ≃L[ℂ] F := ⟨e,he,hi⟩
  have := first_quotient N
  refine ⟨i.symm.toHomeomorph.isInducing.firstCountableTopology,?_⟩
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : UniformSpace (E ⧸ N) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (E ⧸ N) := isUniformAddGroup_of_addCommGroup
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  let j : (E ⧸ N) ≃ᵤ F := ⟨i.toLinearEquiv.toEquiv,i.toContinuousLinearMap.uniformContinuous,
    i.symm.toContinuousLinearMap.uniformContinuous⟩
  exact j.completeSpace_iff.mp (QuotientAddGroup.completeSpace_right _ N.toAddSubgroup)

theorem smooth_quotient {X Y : Theory.Action A.G}
    (h : X ∈ (smoothCategory d).cw) (t : X.Quotient Y) : Y ∈ (smoothCategory d).cw := by
  change CasselmanWallach d (operators X) at h
  obtain ⟨q,he,hq,ho⟩ := t
  have := h.count
  obtain ⟨hy,hy'⟩ := open_quotient_frechet h.complete q ho hq
  exact h.descend (π := operators X) q ho hq (ρ := operators Y) (fun g x ↦ he g x) hy'

theorem smooth_simple_quotients (d : A.CoverData) :
    OrdinaryPair.SimpleQuotients (smoothCategory d).cw :=
  fun _ h _ t _ ↦ smooth_quotient h t

end InductionStep.ClassicalGroup
end BMSZ.Analysis.SectionTen
