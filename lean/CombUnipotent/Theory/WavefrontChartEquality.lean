import CombUnipotent.Theory.WavefrontChartCompact
import CombUnipotent.Theory.WavefrontBranchDensity

/-! # Equality for all measurable nonnegative functions on a top branch -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable {hp : Isotropic C P} {A : Set (Submodule ℂ V)} {c : ℝ≥0}
  {u : RealClasses hp.adapted.space ys} {v : RealClasses C (induceComplex s (finrank ℂ P) ys)}
  {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
  (W : PatchWindow hp N (RealClasses.ofMatrix hN hn) v A c)
  (U : realRadical C P ≃L[ℝ] realRadical C P)
  (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y)
  (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
  (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P) [NeZero c]
    {M : Orbital hp.adapted.space ys}
    {D : Orbital C (induceComplex s (finrank ℂ P) ys)}
    (hm : OrbitalCoordinates M)
    (hdensity : ∀ z, LiouvilleRule z (D.μ z))

include hU hs hk hd hb hm hdensity

theorem PatchWindow.equation (ha : IsOpen A)
    {q : Chart V → ℝ≥0∞} (hq : Measurable q) (ht : Function.support q ⊆ W.target) :
    (∫⁻ p in {p : Domain C P | mark p ∈ A}, q (base hp p)
      ∂(M.μ (RealClasses.ofMatrix hN hn)).prod
        (verticalMeasure (compactHaar C) (radicalHaar U c))) =
      ∫⁻ x, q x ∂D.μ v :=
  (W.source_volume (M.concentrated _) ht U hq (hm.invariant _) (hm.integration _) ha).trans
    (W.target_volume U hU hs hk hd hb (hdensity v) hq ht).symm

theorem PatchWindow.integrals (ha : IsOpen A) :
    BranchIntegrals hp (verticalMeasure (compactHaar C) (radicalHaar U c))
      (M.μ (RealClasses.ofMatrix hN hn)) (D.μ v) A W.target := by
  intro f hf hs' _
  have hq : Measurable (ENNReal.ofReal ∘ f) :=
    (ENNReal.continuous_ofReal.comp hf.1.continuous).measurable
  exact W.equation U hU hs hk hd hb hm hdensity ha hq
    ((Function.support_comp_subset ENNReal.ofReal_zero f).trans hs')

end BMSZ.Theory.WavefrontRow.Incidence.Germs
