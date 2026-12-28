import CombUnipotent.Theory.WavefrontColumnStrong

/-! # Realization of each smoothing column in the registered section space -/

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

def onFlag : Measure u.frame.native.par.P :=
  (μ.dl.prod d.dn).map (splitPair u)

theorem onFlag_haar : (onFlag u d μ).IsHaarMeasure := split_haar u μ.dl d.dn

include hp in
theorem realized (f : d.target.test) (hl : LeftSmooth f.val) (t : U.G) (x : E) :
    ∃ y : Y.X, ∀ h, Frechet.Represents (onFlag u d μ)
      (vector (onP u π ψ hπ hψ) f.val t x h) (V.ev h y) := by
  have := onFlag_haar u d μ
  have hw := onP_strong u π ψ hπ hψ d hp
  obtain ⟨φ,r⟩ := exists_vector (flag_closed u) hw (d.cont f) (d.compact f) (onFlag u d μ) t x
  have hc : Covariant u π ψ hπ hψ φ := by
    intro l n h
    exact (transform (onFlag u d μ) r (splitPair u (l,n)) h).trans
      (on_split u π ψ hπ hψ l n (φ h))
  obtain ⟨y,hy,_⟩ := (realization u π ψ hπ hψ V φ).mpr
    ⟨smooth (flag_closed u) hw (d.compact f) (onFlag u d μ) r hl,hc⟩
  exact ⟨y,fun h ↦ hy h ▸ r h⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
