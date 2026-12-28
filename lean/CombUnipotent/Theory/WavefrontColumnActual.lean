import CombUnipotent.Theory.WavefrontColumnFinite

/-! # A finite-rank kernel for each admissible row and each compact-bifinite test -/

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
    [SeparatingDual ℂ E] [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)
    {Y : Sections U} (V : VectorSection u ψ π Y)
    (hp : ∀ x, Continuous (fun g ↦ π g x))

include hp in
theorem finite (ha : Admissible U.native.K (sectionAction Y))
    (f : d.target.test) (hl : LeftSmooth f.val) (hb : Bifinite U.native.K f.val) :
    ∃ D : FiniteSeries U.native.K E Y.X, ∀ k t x L, smoothKernel u d μ π ψ hπ hψ f k t x L =
      ∑ i, D.b i t * D.d i x * L (V.ev k.val (D.v i)) := by
  have := onFlag_haar u d μ
  obtain ⟨T,hT,h⟩ := columns u d μ π ψ hπ hψ V hp f hl
  obtain ⟨D,e⟩ := separated (ρ := sectionAction Y) (T := T)
    V.ev V.right V.separate hT (flag_closed u) (onP_strong u π ψ hπ hψ d hp)
    (d.cont f) (d.compact f) ha hb
  let D' : FiniteSeries U.native.K E Y.X := D
  refine ⟨D',fun k t x L ↦ ?_⟩
  have e' : T t x = ∑ i, (D'.b i t * D'.d i x) • D'.v i := e t x
  rw [h k t x L,e']
  simp only [map_sum,map_smul,smul_eq_mul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
