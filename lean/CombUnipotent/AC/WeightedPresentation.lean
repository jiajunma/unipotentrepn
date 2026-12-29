import CombUnipotent.AC.CompactSymbol

/-! # The filtered presentation on the actual weighted tensor -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial BMSZ.AC.Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

open Filtered Filtered.Natural
variable {M : HC s X} (F : HC.Filtration M)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hs : ClassicalCover s)

namespace Model

theorem weighted_presentation :
    Relative.Presentation (U := ↥(Z.weighted F).rees) (fun g ↦ (Z.weightedCompact F hv hs g).lift)
      (Z.gradedCompact F hv hs) (Z.weighted F).shift (Z.weightedReduce F)
      (fun i ↦ (Z.weightedTrace d F i).lift) (d.graph F.levels.Gr) := by
  obtain ⟨h₀,h₁,h₂⟩ := Z.weighted_strict F hv hs
  refine Relative.of_filtered (Z.weightedCompact F hv hs) (Z.weightedTrace d F) _ _ _
    (Z.weighted_onto F) (Z.weighted_ker F) (Z.weighted_compact F hv hs)
    (Z.weighted_graph d F) h₀ h₁ h₂ ?_ ?_
  · simp only [Z.weighted_axis d F hv hs]
    exact Relative.basis_cov (Z.relative M hv hs) d.axes
  intro i j x
  rw [Z.weighted_axis d F hv hs,Z.weighted_axis d F hv hs]
  exact Relative.pair_bracket (Z.sourceHC hs hv) M hs _ _ x

end Model

end BMSZ.AC
