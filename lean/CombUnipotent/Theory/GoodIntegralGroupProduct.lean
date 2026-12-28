import CombUnipotent.Theory.GoodIntegralLocalProduct
import CombUnipotent.Theory.GoodIntegralJointCompact

/-! # From compact values to ordinary smoothness on a product chart -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

variable (C : CompactCoordinates R.native.K)
  (m : Multiplication u.frame.native.large R.native.K.subtype)

include C in
/-- Smoothness from the compact values and the character alone. No
ambient action on the compact picture is needed. -/
theorem smooth_from_compact (hψ : Continuous ψ) {f : C(R.native.K,ℂ)}
    (hf : f ∈ Extension.smooth {d | Direction d}) {W : R.G → ℂ}
    (hW : ∀ (p : u.frame.native.large) (a : R.native.K),
      W (p.val * R.native.K.subtype a) = u.frame.native.char ψ p * f a)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X → R.G}
    (hx : Continuous x) (hs : ContDiff ℝ ∞ (m.T ∘ x)) :
    ContDiff ℝ ∞ (W ∘ x) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨p,b,he⟩ := u.frame.native.decompose (x z)
  let r := R.native.K.subtype b
  let y (t) := p.val⁻¹ * x t * r⁻¹
  have hy : Continuous y := (continuous_const.mul hx).mul continuous_const
  have h₀ : y z = 1 := by simp [y,he,r]
  have hm : ContDiff ℝ ∞ (m.T ∘ y) := by
    simp only [y,Function.comp_def,map_mul]
    exact (contDiff_const.mul hs).mul contDiff_const
  obtain ⟨a,ha,hh⟩ := m.split continuous_subtypeVal hy h₀ hm
  rw [C.ordinary] at hf
  have hm' : ContDiff ℝ ∞ (C.R ∘ fun t ↦ m.k t * b) := by
    simp only [Function.comp_def,map_mul]
    exact (m.compact.matrix C.line).1.mul contDiff_const
  have hj := Extension.ordinary_in_matrix C.retract C.near
    (f := f) hf (m.compact.continuous.mul continuous_const) hm'
  have hg : ContDiff ℝ ∞ (fun t ↦ u.frame.native.char ψ (p * m.p t)) := by
    simp only [map_mul]
    exact contDiff_const.mul (word_regular (u.frame.native.char_cont hψ) m.parabolic)
  apply ((hg.mul hj).contDiffAt.comp z ha).congr_of_eventuallyEq
  filter_upwards [hh] with t ht
  have e : x t = (p * m.p (a t)).val * R.native.K.subtype (m.k (a t)) * r := by
    change p.val⁻¹ * x t * r⁻¹ = _ at ht
    have h := congrArg (fun g ↦ p.val * g * r) ht
    simpa only [← mul_assoc,mul_inv_cancel,one_mul,inv_mul_cancel_right,Subgroup.coe_mul] using h
  rw [Function.comp_apply,e,mul_assoc]
  unfold r
  rw [← map_mul]
  exact hW _ _

end Directional

end BMSZ.Theory.GoodIntegral
