import CombUnipotent.Analysis.IntegralTenChain
import CombUnipotent.Analysis.QuotientDualMultiplicity

/-! # The positive full lift is irreducible -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  {V J : Type*} [AddCommGroup V] [Module ℂ V] {F : Layers V X}
variable [TopologicalSpace X] {t : G →* (X →L[ℂ] X)}
  {K : Type*} [Group K] {i : K →* G} {P : Paths V G J} [Fintype J]
variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
variable [SecondCountableTopology K]
variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
  [FirstCountableTopology X] [T2Space X]
  (hc : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _))
  (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
  (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)

include hs hc in
theorem admissible (hm : IrreducibleMultiplicity i t) : Admissible dk i t := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have := separating (X := X)
  exact finite_rank_of_separation i t
    (fun h ↦ (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr h)
    ((finiteMultiplicity_iff i t dk).mpr hm) hs
    (accepts_compact (i := fun k ↦ (i k)⁻¹) hs)

include dk hs hc hsep in
theorem irreducible_of_good {B : Form X} (h : Layers.Good P i t F)
    (hu : Howe t) (hm : IrreducibleMultiplicity i t)
    (b : UnitaryForm (fun g ↦ t g) B) :
    Positive.Irreducible (fun g ↦ (t g).toLinearMap) := by
  have hf := noetherian (dk := dk) h hs hsep hc
  have ha := admissible (dk := dk) hc hs hm
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have hc' (x : X) : Continuous fun k ↦ t (i k) x := by
    simpa only [Function.comp_def,map_inv,inv_inv] using (hs x).comp continuous_inv
  exact irreducible b hf hu ha (accepts_compact hc') hs hsep

end InductionStep

end BMSZ.Analysis.SectionTen
