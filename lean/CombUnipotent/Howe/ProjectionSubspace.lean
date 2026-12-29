import CombUnipotent.Howe.ProjectionLength

/-!
# Compact-finite vectors in a closed invariant subspace

Take the preimage of the closed subspace under the original
realization. Prove stability on both sheets and all directions,
then identify the actual finite vectors by the inclusion.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open BMSZ.Howe.Scale Analysis.StarExact.Decay
open Theory.GoodIntegral.Generation
variable {S : ClassicalGroup} {d : S.CoverData}
  {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
  {σ : S.G →* (E →L[ℂ] E)} {j : X →ₗ[ℂ] E}
  {n : ℤ} {s : Cover (ClassicalLift.Points S) S.space}
  {M : HC (Cycle.Stabilizer.SquareRoot.cover S.space S.sig.kind n) X}
  (r : RealizesFinite d σ M j) (a : CasselmanWallach d σ)
  (hs : ClassicalCover (Cycle.Stabilizer.SquareRoot.cover S.space S.sig.kind n))
  (U : Invariant σ)

include a in
theorem restricted_category :
    CasselmanWallach d (restricted σ U.val U.prop.2) :=
  injective_length (restricted_smooth a.toSmoothModerate U.val U.prop.1 U.prop.2)
    a U.val.subtypeL U.val.subtype_injective (fun _ _ ↦ rfl)

def toSubspace (j : X →ₗ[ℂ] E) : U.val.comap j →ₗ[ℂ] U.val :=
  (j.comp (U.val.comap j).subtype).codRestrict _ fun x ↦ x.prop

include r in
theorem subspace_range :
    LinearMap.range (toSubspace U j) = FinitePart S (restricted σ U.val U.prop.2) := by
  let τ := restricted σ U.val U.prop.2
  have e : ∀ g x, U.val.subtypeL (τ g x) = σ g (U.val.subtypeL x) := fun _ _ ↦ rfl
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    apply finite_preimage U.val.subtypeL U.val.subtype_injective e
    change j x.val ∈ FinitePart S σ
    rw [← r.image]
    exact LinearMap.mem_range_self _ _
  intro y hy
  have h : y.val ∈ FinitePart S σ := FiniteOrbit.map U.val.subtypeL e hy
  rw [← r.image] at h
  obtain ⟨x,hx⟩ := h
  exact ⟨⟨x,show j x ∈ U.val from hx.symm ▸ y.prop⟩,Subtype.ext hx⟩

include r a hs in
theorem subspace_realization :
    ∃ T : HC (Cycle.Stabilizer.SquareRoot.cover S.space S.sig.kind n) (U.val.comap j),
      T.FiniteLength ∧ RealizesFinite d (restricted σ U.val U.prop.2) T (toSubspace U j) := by
  have := a.poly
  have := a.separated
  have := Moment.separating (X := E)
  let τ := restricted σ U.val U.prop.2
  have e : ∀ g x, U.val.subtypeL (τ g x) = σ g (U.val.subtypeL x) := fun _ _ ↦ rfl
  obtain ⟨B,_⟩ := (restricted_category a U).length
  obtain ⟨D,hD⟩ := r.derivative
  have hd (u) (x : U.val.comap j) :
      j (M.D (HC.direction S.space u) x.val) = (B.act u (toSubspace U j x)).val :=
    (hD u x.val).trans (B.intertwines_act U.val.subtypeL e D u (toSubspace U j x)).symm
  have h : M.Invariant (U.val.comap j) := by
    apply M.stable_directions hs.sheets
    · intro g x hx
      obtain ⟨k,hk⟩ := lift_onto d n g
      change j (M.K g.val x) ∈ U.val
      rw [← hk,r.compact]
      exact U.prop.2 _ _ hx
    · intro u x hx
      change j (M.D _ x) ∈ U.val
      exact (hd u ⟨x,hx⟩).symm ▸ (B.act u (toSubspace U j ⟨x,hx⟩)).prop
  refine ⟨HC.sub h,(HC.inclusion h).of_injective (U.val.comap j).subtype_injective
    (finite_of_realization r a),?_,subspace_range r U,?_,B,?_⟩
  · intro x y he
    exact Subtype.ext (r.injective (congrArg Subtype.val he))
  · intro k x
    exact Subtype.ext (r.compact k x.val)
  · intro u x
    exact Subtype.ext (hd u x)

end BMSZ.Theory.Paper.Howe
