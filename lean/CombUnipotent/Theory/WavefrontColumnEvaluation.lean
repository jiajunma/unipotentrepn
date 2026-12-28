import CombUnipotent.Theory.WavefrontColumnSection

/-! # The compact evaluation of a column is the computed double kernel -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable (d : TraceTests u) (μ : ProductMeasure u d)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)
    {Y : Sections U} (V : VectorSection u ψ π Y)
    (hp : ∀ x, Continuous (fun g ↦ π g x))

omit [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E] in
theorem entry_kernel (f : d.target.test) (k t : U.native.K) (x : E) (L : E →L[ℂ] ℂ)
    {v : E} (r : Frechet.Represents (onFlag u d μ)
      (vector (onP u π ψ hπ hψ) f.val t.val x k.val) v) :
    L v = smoothKernel u d μ π ψ hπ hψ f k t x L := by
  let N := u.frame.native.par.N
  let : LocallyCompactSpace N := (radical_closed u).locallyCompactSpace
  let : LocallyCompactSpace (Levi u) := (levi_isClosed u).locallyCompactSpace
  let : SecondCountableTopology N :=
    inferInstanceAs (SecondCountableTopology (N : Set U.G))
  let : SecondCountableTopology (Levi u) :=
    inferInstanceAs (SecondCountableTopology (Levi u : Set U.G))
  let a := vector (onP u π ψ hπ hψ) f.val t.val x k.val
  have hi : Integrable (fun p ↦ L (a p)) ((μ.dl.prod d.dn).map (splitPair u)) := (r L).1
  have hm := (split_continuous u).measurable
  rw [(r L).2,onFlag,integral_map hm.aemeasurable hi.aestronglyMeasurable,
    integral_prod (fun z ↦ L (a (splitPair u z))) (hi.comp_measurable hm)]
  apply integral_congr_ae
  refine Eventually.of_forall fun l ↦ ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun n ↦ ?_
  dsimp only [a,vector,entry]
  erw [on_split,map_smul,map_smul]
  rw [mul_assoc k.val⁻¹ l.val n.val]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
