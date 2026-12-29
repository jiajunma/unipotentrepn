import CombUnipotent.LeviExtension.ZeroSection
import CombUnipotent.Theory.WavefrontEvery

/-! # Actual source weak cycles and both determinant choices -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

variable {S : ClassicalGroup} {d : S.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {H L : Type} [Group H] [Group L]
  {p : S.G × H →* L} {τ : L →* (E →L[ℂ] E)}

open Analysis.QuotientDual

variable {F : Layers S.V E} {V I : Type} [AddCommGroup V] [Module ℂ V]
  {P : Paths V H I} [Fintype I]

open Module MvPolynomial
attribute [local instance] jointModule joint_tower

open Cycle.Stabilizer.FamilyBounds Orbit

open Cycle Cycle.Stabilizer
open ClassicalSpace ClassicalSpace.PolarOrbit Cayley.KS

variable {B : Differential P (linearAction p τ)} {xs : DualPart} {v : SYD.Cycle}
  (h : ZeroSection d F B)

include h

theorem ZeroSection.actual (w : (Weak.actual d xs).has (restriction p τ) v) :
    jointReads S.V V F.Gr (orbitRanks S.space xs) v :=
  (h.reads _ v).mpr (WavefrontRow.read d xs w h.good)

theorem ZeroSection.determinant [T2Space E] [ContinuousSMul ℂ E]
    {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {π : S.G →* (X →L[ℂ] X)} (w : (Weak.actual d xs).has π v)
    (δ : Bool) (e : X ≃L[ℂ] E)
    (he : ∀ g x, e (π g x) = choice S δ g • restriction p τ g (e x)) :
    jointReads S.V V F.Gr (orbitRanks S.space xs) v :=
  (h.reads _ v).mpr (WavefrontRow.read_twisted d xs w (Weak.unit S δ)
    (choice_square S δ) e he h.good)

omit h in
theorem kernel_fixed (a : S.G) (b : H) (hab : p (a,b) = 1) (x : E) :
    restriction p τ a (linearAction p τ b x) = x := by
  rw [← factors,hab,map_one]
  rfl

end BMSZ.Theory.LeviExtension
