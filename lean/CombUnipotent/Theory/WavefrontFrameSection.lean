import CombUnipotent.Theory.WavefrontFramePoint

/-! # The quotient and radical factors in the actual parametrization -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

variable {ι κ : Type} (hp : Isotropic C P)
  (k : realRadical C P → C.compactGroup) (n : E → Chart (middle C P))

variable {k n hp} {p : BranchDomain C P E} {a : FlagVelocity C P}
    (h : TangentRegular hp (chart.symm (n p.2.1)) (chart.symm (slicePoint hp n p)))
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (U : realRadical C P ≃L[ℝ] realRadical C P)
    (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y)
    (c : ℝ≥0) [NeZero c]

abbrev radicalHaar (U : realRadical C P ≃L[ℝ] realRadical C P) (c : ℝ≥0) :
    Measure (realRadical C P) := pairedHaar (E := ↥(realRadical C P)) U c

def radicalScale : ℝ≥0 :=
  (radicalHaar U c).addHaarScalarFactor (radicalLebesgue C P)

theorem radicalHaar_eq : radicalHaar U c = radicalScale U c • radicalLebesgue C P :=
  Measure.isAddLeftInvariant_eq_smul_of_innerRegular _ _

include h hU in
theorem sectionPoint_density (ha : a.At k p.2.2) (d : OrthonormalBasis ι ℝ (realRadical C P))
    {b : Basis κ ℝ E} {w : ℝ} (hn : ParamDensity hp.adapted.space b n p.2.1 w) :
    ParamDensity C (d.toBasis.prod (b.prod d.toBasis)) (sectionPoint hp k n) p
      (w * (c * a.jacobian) * radicalScale U c) := by
  obtain ⟨he,hd,v,hv,rfl⟩ := hn
  refine paramDensity_mk (section_operator hp k n p) (sectionPoint_diff hp ha he) ?_
    (fun i ↦ orbitTransport _ _ (h.frame a d.toBasis v i))
    (sectionPoint_frame h ha he d.toBasis b v hv) (h.frame_paired U hU a d v _ c).symm
  rw [← (orbitTransport _ _).finrank_eq,h.dimension,hd,Fintype.card_sum,Fintype.card_sum,
    radicalDimension,finrank_eq_card_basis d.toBasis]
  omega

end BMSZ.Theory.WavefrontRow.Incidence.Germs
