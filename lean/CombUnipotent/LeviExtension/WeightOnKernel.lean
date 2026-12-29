import CombUnipotent.LeviExtension.ReadingOnClosed
import CombUnipotent.LeviExtension.WeightOffQuotient
import CombUnipotent.Analysis.IntegralCompareAdditive

/-! # Open weights for closed images with a smaller quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Moment.Cycle.Stabilizer.FamilyBounds OrbitFibre

variable {U : ClassicalGroup} (d : U.CoverData) (xs : DualPart)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [PolynormableSpace ℂ Y] [CompleteSpace Y] [T2Space Y] [FirstCountableTopology Y]
  {r : U.G →* (Y →L[ℂ] Y)} {a : SYD.Cycle}

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : U.G → X →L[ℂ] X} {p : X →L[ℂ] Y}
  {Q : Type} [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q]
  [IsTopologicalAddGroup Q] [SeparatingDual ℂ Q] [T2Space Q]
  {v : U.G → Q →L[ℂ] Q} {q : Y →L[ℂ] Q}

open StarExact

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

/-- An equivariant surjection whose quotient misses the open points
preserves the open weight of the measured subspace. It suffices that
the latter maps onto the compact finite part of the kernel. -/
theorem weight_on_kernel
    (hx : (Weak.actual d xs).has t a)
    (hg : InductionStep.Genuine U.native.defining r)
    (hr : ∀ y, Continuous fun g ↦ r g y)
    (hi : Function.Injective p) (he : ∀ g x, p (t g x) = r g (p x))
    (hq : Function.Surjective q) (heq : ∀ g y, q (r g y) = v g (q y))
    (hin : ∀ x, p x ∈ q.ker)
    (hfin : ∀ y ∈ q.ker, FiniteOrbit U.native.K.subtype r y → y ∈ Set.range p)
    {G : Layers U.V Y} (hG : Layers.Good (U.native.paths d.finite) U.native.K.subtype r G)
    (hdis : ∀ H, Layers.Good (U.native.paths d.finite) U.native.K.subtype v H →
      let O := Moment.Cycle.orbitRanks U.space xs
      ∀ j ∈ O.points, Moment.point (O.matrix j) ∉ Module.support (Poly U.V) H.Gr)
    {W : Type} [CommRing W] (w : SYD.Point → W) :
    orbit_weight w a = fibre_weight (Moment.Cycle.orbitRanks U.space xs) w G.Gr := by
  have : SeparatingDual ℂ Y := Moment.separating
  have ha := Weak.compact_admits (A := U) hr
  obtain ⟨B,hb,hG'⟩ := hG.explicit_image ha.strong ha.average q hq heq
  have := Polarized.graded_noetherian hG'
  have hs (g y) (hy : y ∈ q.ker) : r g y ∈ q.ker := by
    change q (r g y) = 0
    rw [heq,show q y = 0 from hy,map_zero]
  have hu := G.preserves_ker q.toLinearMap B.act hb
  have hcut := hG.cut_good q.isClosed_ker hs hu
  have wr := reading_on_closed d xs hx hg hr q.isClosed_ker hs hi he hin hfin hcut
  rw [weight_of_reading _ _ wr]
  exact weight_off_quotient _ (G.cut_maps _ hu).induced (G.maps _ _ hb).induced
    (G.cut_injective _ hu) (G.graded_exact _ _ hb) (hdis _ hG') w

end BMSZ.Theory.LeviExtension
