import CombUnipotent.Analysis.WeakPositive

/-! # The regular approximation argument with one arbitrary compact smoothing kernel -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk] {Ξ : G → ℝ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  {r : ℕ}
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [CompleteSpace P] [dg.IsInvInvariant] {π : Action G P}

/-- The smoothed product is positive for all vectors. The second action
does not require a reproducing kernel or a complete vector space. -/
theorem XiFormula.hls_smooth (X : XiFormula dk Ξ) (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (hw : WeakRegular dg τ)
    (u : Fin r → P) (v : Fin r → Q) (κ : C(K,ℂ))
    (hi : ∀ i j, Integrable (fun g ↦ coeff π (u i) (u j) g * (Ξ g : ℂ)) dg) :
    Integrable (fun g ↦ ∑ i, ∑ j, coeff π (u i) (u j) g *
      kAverage dk κ κ (coeff τ (v i) (v j)) g) dg ∧
    Nonnegative (∫ g, ∑ i, ∑ j, coeff π (u i) (u j) g *
      kAverage dk κ κ (coeff τ (v i) (v j)) g ∂dg) :=
  X.hls_family hπ hτ hw u v (fun _ ↦ κ) hi

end BMSZ.Analysis.Positive
