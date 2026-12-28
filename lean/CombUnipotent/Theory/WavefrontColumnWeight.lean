import CombUnipotent.Theory.WavefrontColumnProjection

/-! # The normalized inducing action on the whole lifted parabolic -/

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

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)

def weightedAction (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ) (l : Levi u) : E →L[ℂ] E :=
  (Real.sqrt (delta u l) : ℂ) •
    (⟨(inducing u π ψ hπ hψ).act l,(inducing u π ψ hπ hψ).cont l⟩ : E →L[ℂ] E)

theorem weighted_apply (l : Levi u) (x : E) :
    weightedAction u π ψ hπ hψ l x =
      (Real.sqrt (delta u l) : ℂ) • (inducing u π ψ hπ hψ).act l x := rfl

def onLevi (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ) : Levi u →* (E →L[ℂ] E) where
  toFun := weightedAction u π ψ hπ hψ
  map_one' := by
    ext x
    rw [weighted_apply,map_one,Real.sqrt_one,Complex.ofReal_one,one_smul,map_one]
    rfl
  map_mul' l m := by
    ext x
    rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,weighted_apply,
      weighted_apply,weighted_apply,map_mul,Real.sqrt_mul (delta_pos u l).le,
      Complex.ofReal_mul,map_mul,map_smul,smul_smul]
    rfl

def onP (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ) : u.frame.native.par.P →* (E →L[ℂ] E) :=
  (onLevi u π ψ hπ hψ).comp (project u)

theorem on_split (l : Levi u) (n : u.frame.native.par.N) (x : E) :
    onP u π ψ hπ hψ (splitPair u (l,n)) x =
      (Real.sqrt (delta u l) : ℂ) • (inducing u π ψ hπ hψ).act l x := by
  change weightedAction u π ψ hπ hψ (part u (splitPair u (l,n))) x = _
  rw [part_split,weighted_apply]

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
