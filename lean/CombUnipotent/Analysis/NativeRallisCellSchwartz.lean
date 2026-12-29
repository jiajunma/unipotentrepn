import CombUnipotent.Analysis.NativeRallisBlockTarget

/-! # The normalized Schwartz induction in (7.15)–(7.17) -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional.OnBlocks
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind}
  {Z : BlockRow AG UG RG s}

/-- A quotient of the entire Schwartz space by the scalar averaging map.
The sample map realizes every rapid function and the target values
separate points. Right translation acts on those values. -/
inductive SchwartzSeries (u : Z.Coordinates) (θ : u.frame.native.W.small → ℂ)
    (P : Sections UG) (v : P.X → UG.G → ℂ) : Prop
  | average {F₀ J T : Type}
      [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
      [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]
      [NormedAddCommGroup T] [NormedSpace ℝ T] {r : J → T → UG.G}
      {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
      (S : Packing.Source F₀ (NativeCoordinates.action u.second.e)
        u.frame.native.W.small.subtype ds θ r v)
      (h : Schwartz.Full (size (NativeCoordinates.action u.second.e)) S.sample)
      (right : ∀ g f y, v (P.τ g f) y = v f (y*g)) :
      SchwartzSeries u θ P v

namespace SchwartzSeries
variable {u : Z.Coordinates} {θ : u.frame.native.W.small → ℂ}
  {P : Sections UG} {v : P.X → UG.G → ℂ}

theorem injective (s : SchwartzSeries u θ P v) : Function.Injective v := by
  cases s with
  | average S _ _ => exact S.separate

theorem injective_extension (s : SchwartzSeries u θ P v)
    {X : Type*} (a : P.X → X) (f : X → UG.G → ℂ)
    (he : ∀ x y, f (a x) y = v x y) : Function.Injective a := by
  intro x z h
  apply s.injective
  funext y
  rw [← he,← he,h]

end SchwartzSeries
end BMSZ.Theory.GoodIntegral.Directional.OnBlocks
