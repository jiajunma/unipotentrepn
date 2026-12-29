import CombUnipotent.Howe.Average
import CombUnipotent.Analysis.StarCompactRange

/-!
# The projection theorem for a closed invariant relation

A dense projection contains every compact finite vector by continuity and
finite rank of the reproducing average. Rapid generation then lifts arbitrary
vectors, and the Fréchet open mapping theorem gives strictness. Neither a
contragredient nor a separate dual globalization is needed.
-/

noncomputable section
namespace BMSZ.Howe
open Analysis Analysis.OpenCell Analysis.OpenCell.Frechet Analysis.QuotientDual
open MeasureTheory

variable {G K E F : Type*} [Group G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [T2Space F] [CompleteSpace F] [FirstCountableTopology F]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (F →L[ℂ] F)}
  {L : Submodule ℂ (E × F)}
  (hc : IsClosed (L : Set (E × F)))
  (hs : ∀ g x y, (x, y) ∈ L → (π g x, σ g y) ∈ L)

section Compact

variable [Group K] [TopologicalSpace K] [CompactSpace K] [ContinuousInv K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K] [MeasurableInv K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  {i : K →* G}

include hc hs in
theorem lift_finite (hd : DenseRange (fun z : L ↦ z.val.1))
    (he : ∀ x, Continuous fun k ↦ π (i k) x)
    (hf : ∀ y, Continuous fun k ↦ σ (i k) y)
    (ha : Admissible dk i π) {x} (hx : FiniteOrbit i π x) :
    ∃ y, (x, y) ∈ L := by
  obtain ⟨κ, hκ, hfin, h⟩ := StarExact.reproduced_inverse (finite_reproduced dk i π x (he x) hx)
  have he' (u) : Continuous fun k ↦ π (i k)⁻¹ u := by
    simpa only [Function.comp_def, map_inv] using (he u).comp continuous_inv
  have hf' (v) : Continuous fun k ↦ σ (i k)⁻¹ v := by
    simpa only [Function.comp_def, map_inv] using (hf v).comp continuous_inv
  obtain ⟨A, hA, e⟩ := compact_average_finite dk hκ hfin he' ha
  obtain ⟨B, b⟩ := compact_average dk (T := fun k ↦ σ (i k)⁻¹) hκ hf'
  have hfix : A x = x := (e x).unique fun M ↦ ⟨(e x M).1, by
    simpa only [map_smul, smul_eq_mul] using h M⟩
  let f := (LinearMap.fst ℂ E F).comp L.subtype
  let U := LinearMap.range (A.toLinearMap.comp f)
  have : FiniteDimensional ℂ U :=
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  have hm : A x ∈ U := by
    refine closure_minimal ?_ (U.isClosed_of_finiteDimensional.preimage A.continuous) (hd x)
    rintro _ ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  rw [hfix] at hm
  obtain ⟨z, hz⟩ := hm
  change A z.val.1 = x at hz
  refine ⟨B z.val.2, hz ▸ ?_⟩
  exact average_pair_mem (e z.val.1) (b z.val.2) hc fun k ↦ hs (i k)⁻¹ _ _ z.prop

end Compact

section Rapid

variable [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [SecondCountableTopology G] {dg : Measure G} [SigmaFinite dg] {r : G → ℝ}

include hc hs in
theorem lift_generated {seed : E → Prop}
    (he : ∀ x, Continuous fun g ↦ π g x) (me : Moderate r π)
    (hf : ∀ y, Continuous fun g ↦ σ g y) (mf : Moderate r σ)
    (hg : Generated dg (Rapid dg r) π seed)
    (hl : ∀ x, seed x → ∃ y, (x, y) ∈ L) :
    Function.Surjective (fun z : L ↦ z.val.1) := by
  intro x
  obtain ⟨n, f, v, h, hv, hx⟩ := hg x
  choose w hw using fun a ↦ hl (v a) (hv a)
  have a (j) := rapid_summable he me (h j) (v j)
  have b (j) := rapid_summable hf mf (h j) (w j)
  have hmem (j) : ((a j).integral, (b j).integral) ∈ L :=
    average_pair_mem (a j).represents (b j).represents hc fun g ↦ hs g _ _ (hw j)
  refine ⟨⟨_, L.sum_mem (t := Finset.univ) (f := fun j ↦ ((a j).integral, (b j).integral)) (fun j _ ↦ hmem j)⟩, ?_⟩
  change (∑ j, ((a j).integral, (b j).integral)).1 = x
  have := SectionTen.Moment.separating (X := E)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro M
  rw [Prod.fst_sum, map_sum, hx]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [map_smul, smul_eq_mul] using ((a j).represents M).2

end Rapid

include hc in
omit [T2Space F] in
theorem projection_open (ho : Function.Surjective (fun z : L ↦ z.val.1)) :
    IsOpenMap (fun z : L ↦ z.val.1) := by
  have : CompleteSpace L := hc.isComplete.completeSpace_coe
  have : FirstCountableTopology L :=
    TopologicalSpace.firstCountableTopology_induced _ (E × F) Subtype.val
  have : IsUniformAddGroup L := .comap L.toAddSubgroup.subtype
  have : BaireSpace E := frechet_baire _
  exact open_of_surjective ((ContinuousLinearMap.fst ℂ E F).comp L.subtypeL) ho

end BMSZ.Howe
