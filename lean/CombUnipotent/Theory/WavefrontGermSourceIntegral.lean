import CombUnipotent.Theory.WavefrontGermFubini

/-! # The Levi convolution as the integral of the diagonal kernel -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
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
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)

def weighted (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ) (x : E) (L : E →L[ℂ] ℂ) (l : Levi u) : ℂ :=
  (Real.sqrt (delta u l) : ℂ) * L ((inducing u π ψ hπ hψ).act l x)

def smoothKernel (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ) (f : d.target.test) (k t : U.native.K)
    (x : E) (L : E →L[ℂ] ℂ) : ℂ :=
  ∫ l : Levi u, ∫ n : u.frame.native.par.N,
    f.val (k.val⁻¹ * l.val * n.val * t.val) * weighted u π ψ hπ hψ x L l ∂d.dn ∂μ.dl

theorem source_integral (f : d.target.test) (x : E) (L : E →L[ℂ] ℂ)
    (hc : Continuous (weighted u π ψ hπ hψ x L)) :
    (∫ l, (d.constant u f).val l * L ((inducing u π ψ hπ hψ).act l x) ∂μ.dl) =
      ∫ k, smoothKernel u d μ π ψ hπ hψ f k k x L ∂U.dk := by
  let : LocallyCompactSpace (Levi u) := (levi_closed u d μ).locallyCompactSpace
  let : LocallyCompactSpace u.frame.native.par.N := (radical_closed u).locallyCompactSpace
  let : SecondCountableTopology (Levi u) :=
    inferInstanceAs (SecondCountableTopology (Levi u : Set U.G))
  let : SecondCountableTopology u.frame.native.par.N :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.par.N : Set U.G))
  let F (l : Levi u) (k : U.native.K) :=
    ∫ n, entry u f.val (weighted u π ψ hπ hψ x L) l k n ∂d.dn
  have hi : Integrable (Function.uncurry F) (μ.dl.prod U.dk) :=
    (joint_entry u d μ f hc).integral_prod_left
  apply Eq.trans _ (integral_integral_swap hi)
  refine integral_congr_ae (Eventually.of_forall fun l ↦ ?_)
  change term u d.dn f.val l * _ = _
  simp only [F,entry,weighted,term,integrand,integral_mul_const]
  ring

end BMSZ.Theory.WavefrontRow.Incidence.Germs
