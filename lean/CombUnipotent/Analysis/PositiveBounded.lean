import CombUnipotent.Analysis.PositiveSingle
import CombUnipotent.Analysis.PositiveGeometry

/-! # Definition 6.5 and the six-family positivity and boundedness theorem -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open RootDensity MeasureTheory MeasureTheory.Measure Heisenberg ActualExtension

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
  {A : ClassicalSpace V₀} {M : A.MatrixModel H} {a s x y : Signature} {μ : ℝ}
  [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure]
  (D : Extension G M a)
  {G' : Type*} [Group G'] [TopologicalSpace G']
  {b c l : ℕ}
  {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {π : G →* (E →L[ℂ] E)} {J : Pairing E U} {f : E →L⋆[ℂ] U}
  (F : UnitaryForm (fun g ↦ π g) (realize J f)) (hπ : ∀ x, Continuous fun g ↦ π g x)

  {O : Oscillator (G' × G) l}
  [IsTopologicalAddGroup U] (hf : DenseRange f)
  (hb : QuotientDual.Bounded D.geometry a.kind.mult μ D.profile π J)

include F hπ hf hb

variable {H' : Type*} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
  [T2Space H'] [MeasurableSpace H'] [BorelSpace H']
  {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  {A' : ClassicalSpace V₁} {M' : A'.MatrixModel H'} (D' : Extension G' M' s)

/-- The same matrix integral, with the actual polynomial geometry on both groups. -/
theorem native_specified (T : Symplectic.DualPair D'.defining D.defining O)
    (step : GrowthStep s a μ)
    {p' : Seminorm ℂ (CompletedTensor E (Analysis.Model l))}
    {q' : Seminorm ℂ (CompletedTensor U (Analysis.Model l))}
    {d₀ : ℝ}
    (I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g)) p' q' d₀) :
    OscillatorLift O π f I ∧
      QuotientDual.Bounded D'.geometry s.kind.mult (a.dim - s.kind.nu s.dim) D'.profile
        ((Symplectic.target O).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨h,m,_⟩ := D.single_specified dg F hπ hf hb D' T step I
  exact ⟨h,(QuotientDual.quotient_bound_iff (Symplectic.target O) I D'.geometry
    D'.hc.pos).mpr ⟨m⟩⟩

/-- The single-pair theorem on the full noncompact tangent spaces. -/
theorem native_bounded (T : Symplectic.DualPair D'.defining D.defining O)
    (step : GrowthStep s a μ) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I ∧
      QuotientDual.Bounded D'.geometry s.kind.mult (a.dim - s.kind.nu s.dim) D'.profile
        ((Symplectic.target O).onQuotient I) (Pairing.reduce I.form) := by
  exact D.single_bounded dg F hπ hf hb D' T step D'.geometry

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
