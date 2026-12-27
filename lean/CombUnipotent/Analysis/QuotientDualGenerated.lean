import CombUnipotent.Analysis.QuotientDualModerate
import CombUnipotent.Analysis.TensorQuotientSpace

/-! # Two-sided comparison by admissibility and Schwartz generation -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory Filter Topology

theorem polynormable_image {E Y : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (q : E →L[ℂ] Y) (ho : IsOpenMap q) (hq : Function.Surjective q) :
    PolynormableSpace ℂ Y := by
  have : ContinuousConstSMul ℂ Y := by
    constructor
    intro c
    apply (ho.isQuotientMap q.continuous hq).continuous_iff.mpr
    simpa only [Function.comp_def,map_smul] using
      q.continuous.comp (continuous_const_smul c (T := E))
  let P : SeminormFamily ℂ Y (Projective.Index E) :=
    fun p ↦ TensorQuotient.push q.toLinearMap hq p.val
  suffices WithSeminorms P from this.toPolynormableSpace
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun p ↦ tendsto_iff_comap.mp ?_) ?_
  · have hc : Continuous (P p) := TensorQuotient.continuous_push q hq ho p.prop
    simpa only [map_zero] using hc.tendsto 0
  intro s hs
  have h : q ⁻¹' s ∈ 𝓝 0 :=
    q.continuous.continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨p,hp,hs'⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp h
  apply mem_iInf_of_mem (⟨p,hp⟩ : Projective.Index E)
  apply mem_comap.mpr
  refine ⟨Set.Iio 1,gt_mem_nhds one_pos,fun x hx ↦ ?_⟩
  have hx' : x ∈ (TensorQuotient.push q.toLinearMap hq p).ball 0 1 :=
    (TensorQuotient.push q.toLinearMap hq p).mem_ball_zero.mpr hx
  rw [TensorQuotient.push_ball] at hx'
  obtain ⟨y,hy,rfl⟩ := hx'
  exact hs' hy

theorem polynormable_quotient {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
    (S : Submodule ℂ E) : PolynormableSpace ℂ (E ⧸ S) := by
  exact polynormable_image S.mkQL S.isOpenMap_mkQ S.mkQ_surjective

variable {H K V U W : Type*} [Group H] [Group K]
  [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {dg : Measure H} [SigmaFinite dg]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [CompleteSpace V]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [PolynormableSpace ℂ U] [FirstCountableTopology U] [CompleteSpace U]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]
  {π : H →* (V →L[ℂ] V)} {σ : H →* (U →L[ℂ] U)} {ρ : H →* (W →L[ℂ] W)}
  {B : Pairing V U} {C : Pairing V W}
  {i : K →* H} {r : H → ℝ}

/-- Conditions on a single representation, independent of the pairing. -/
structure SchwartzGenerated {U : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] (dg : Measure H) (r : H → ℝ)
    (i : K →* H) (σ : H →* (U →L[ℂ] U)) : Prop where
  strong : ∀ u, Continuous fun g ↦ σ g u
  moderate : Moderate r σ
  generate : Generated dg (Rapid dg r) σ (FiniteOrbit i σ)

section
omit [IsTopologicalGroup H] [IsTopologicalGroup K] [dk.IsMulRightInvariant]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [CompleteSpace V]

omit [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W] in
include dk in
theorem match_all (b : Paired π σ B) (c : Paired π ρ C)
    (hi : Continuous i) (ha : Admissible dk i π) (a : SchwartzGenerated dg r i σ)
    (d : SchwartzGenerated dg r i ρ) (w : W) : ∃ u, ∀ x, B x u = C x w := by
  apply b.match_generated c (accepts_rapid a.strong a.moderate) d.generate _ w
  intro y hy
  exact b.match_seed c ha (accepts_compact (fun u ↦ (a.strong u).comp hi)) y
    (finite_reproduced dk i ρ y ((d.strong y).comp hi) hy)

include dk in
/-- Neither closed image, smoothing nor Dixmier–Malliavin is used. -/
theorem identify_admissible (b : Paired π σ B) (c : Paired π ρ C)
    (hi : Continuous i) (ha : Admissible dk i π) (a : SchwartzGenerated dg r i σ)
    (d : SchwartzGenerated dg r i ρ) :
    ∃ e : U ≃L[ℂ] W, (∀ x u, C x (e u) = B x u) ∧ ∀ g u, e (σ g u) = ρ g (e u) := by
  choose j hj using match_all (dk := dk) c b hi ha d a
  let f : U →ₗ[ℂ] W := {
    toFun := j
    map_add' x y := c.ext (fun z ↦ by simp only [map_add,hj])
    map_smul' k x := c.ext (fun z ↦ by simp only [map_smul,hj,RingHom.id_apply]) }
  have hf (x u) : C x (f u) = B x u := hj u x
  have hsur : Function.Surjective f := by
    intro w
    obtain ⟨u,hu⟩ := match_all (dk := dk) b c hi ha a d w
    exact ⟨u,c.ext fun x ↦ (hf x u).trans (hu x)⟩
  let e := LinearEquiv.ofBijective f ⟨b.injective f hf,hsur⟩
  have hw : @CompleteSpace W (IsTopologicalAddGroup.rightUniformSpace _) := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance
  have hu : @CompleteSpace U (IsTopologicalAddGroup.rightUniformSpace _) := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance
  have he (x w) : B x (e.symm w) = C x w := by
    rw [← hf]
    exact congrArg (C x) (e.apply_symm_apply w)
  exact ⟨⟨e,b.continuous_map c hu hw f hf,c.continuous_map b hw hu e.symm.toLinearMap he⟩,
    hf,b.equivariant c f hf⟩

end

include dk in
theorem identify_generated (b : Paired π σ B) (c : Paired π ρ C)
    (hi : Continuous i) (hp : ∀ x, Continuous fun g ↦ π g x)
    (hm : FiniteMultiplicity i π) (a : SchwartzGenerated dg r i σ)
    (d : SchwartzGenerated dg r i ρ) :
    ∃ e : U ≃L[ℂ] W, (∀ x u, C x (e u) = B x u) ∧ ∀ g u, e (σ g u) = ρ g (e u) := by
  have hπ (x) : Continuous fun k ↦ π (i k)⁻¹ x := (hp x).comp hi.inv
  have ha : Admissible dk i π :=
    finite_rank i π b hm hπ (accepts_compact (i := fun k ↦ (i k)⁻¹) hπ)
  exact identify_admissible b c hi ha a d

end BMSZ.Analysis.QuotientDual
