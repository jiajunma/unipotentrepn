import CombUnipotent.Analysis.StarGenerationScalar
import CombUnipotent.Analysis.IntegralTenPrincipal

/-! # The classical radial weight in the strict comparison -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory Real Symplectic.RadialGrowth StarExact

variable {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [OpensMeasurableSpace G]
  {dg : Measure G} {n : ℕ} {J : Coord n → ℝ} {a b ν : ℝ}

/-- Any integer strictly larger than the maximal exponential rate
of the radial density gives an integrable inverse weight. -/
def Cartan.decayWeight (T : Cartan dg J) (hc : Continuous T.coord)
    (d : Density a b ν J) (hb : 0 ≤ b) :
    Decay.Weight dg (weight T.coord) := by
  let m := (exists_nat_gt (2*a*ν)).choose
  have h : 0 < (m : ℝ) - 2*a*ν := sub_pos.mpr (exists_nat_gt (2*a*ν)).choose_spec
  have hw : Continuous (weight T.coord) := by unfold weight mass; fun_prop
  refine ⟨hw,weight_one _,m,?_⟩
  refine T.decay d.nonneg _ ((hw.pow m).inv₀ (fun g ↦
    (pow_pos (one_pos.trans_le (weight_one T.coord g)) _).ne')).aestronglyMeasurable
    h zero_le_one 0 (fun z ↦ -(m:ℝ) * mass z) (by unfold mass; fun_prop) ?_ d.C ?_
  · intro g
    change ‖(exp (mass (T.coord g)) ^ m)⁻¹‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity),poly,pow_zero,one_mul,one_mul,
      neg_mul,exp_neg,exp_natCast_mul]
  intro z
  refine (mul_le_mul_of_nonneg_left (d.upper z) (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ d.pos.le
  apply exp_le_exp.mpr
  unfold rho
  linarith [mul_nonneg hb (moment_nonneg z)]

namespace SectionTen.InductionStep.ClassicalGroup
open Moment QuotientDual

def decayWeight (A : ClassicalGroup) : Decay.Weight A.dg (weight A.native.coord) :=
  (A.native.haar A.dg).cartan.decayWeight
    ((A.native.native.continuous_coord A.sig A.native.matched.fits).comp A.native.cover.cont)
    (A.sig.restrictedDensity (A.native.haar A.dg).subset (A.native.haar A.dg).pos) (sq_nonneg _)

variable {A : ClassicalGroup} (Y : Principal A)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

/-- The hypothesis used by the original strict version of the doubling
argument, now reduced to irreducible scalar lower bounds and good filtrations. -/
theorem Principal.generated [IsTopologicalAddGroup Y.Z] [PolynormableSpace ℂ Y.Z]
    [T2Space Y.Z] {r : A.G →* Y.Z →L[ℂ] Y.Z} (hr : Y.ρ = r)
    {J : Type*} [Fintype J] {P : Paths A.V A.G J}
    {F : Layers A.V Y.X} {B : Layers A.V Y.Z}
    (hc : ∀ x, Continuous fun g ↦ Y.τ g x) (hm : Moderate (weight A.native.coord) Y.τ)
    (hf : Layers.Good P A.native.K.subtype Y.τ F) (hb : Layers.Good P A.native.K.subtype r B)
    (h : SimpleLower A.decayWeight A.native.K.subtype Y.τ)
    (S : Submodule ℂ Y.X) (hs : IsClosed (S : Set Y.X))
    (hS : ∀ g x, x ∈ S → Y.τ g x ∈ S) :
    SchwartzGenerated A.dg (weight A.native.coord) A.native.K.subtype (restricted Y.τ S hS) := by
  have := A.σfinite
  have c := Y.compact
  rw [hr] at c
  exact CompactSource.generated A.decayWeight c hc hm hf hb h S hs hS

end SectionTen.InductionStep.ClassicalGroup

end BMSZ.Analysis
