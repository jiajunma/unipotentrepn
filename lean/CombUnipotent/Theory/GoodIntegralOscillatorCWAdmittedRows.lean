import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedProjection

/-! # Full surjectivity using the admitted one-coordinate targets -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Ordinary
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
variable (Z : P.family.Residue (Lower P.xs)) {L : Sections P.R} (B : Dual P.factors L)
  (e : ∀ r, SiegelResidual.Image P.factors Z B r)
  {T : Set (P.R.G → ℂ)} (c : ∀ j, SmoothDual Z j T)
  (p : ∀ j, SiegelResidual.Projection P.factors Z B j (c j)
    (e (SiegelResidual.reverse j)))
variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (r : characters P.R ∈ D.characters P.R.G)
  (hc : P.s = .Cstar) (hm : SignsMatch Z) (hs : SiegelResidual.Simple Z)

include r hc hm hs

theorem onto_row (j : Lower P.xs) (v : Z.space j) :
    Pi.single j v ∈ (SiegelResidual.quotient P.factors Z B c e p).range := by
  let N := Exact.ann P Z B e {SiegelResidual.reverse j}
  let M := N.map (p j).map.toLinearMap
  have hu := ModuleOf.lift (Z.d j) (Z.phase j)
  have hn := Exact.ann_sub P Z B e {SiegelResidual.reverse j}
  have hM : IsClosed (M : Set (Z.space j)) :=
    restricted r (factor_module P.factors) hu (lower_rank P Z B j (e j) hs) hn
      (SiegelLength.star P hc (SiegelLength.bounds_all P)) (irreducible_bound hu (hs j))
      (p j).map (p j).equivariant
  have hi (g y) (hy : y ∈ M) : SiegelResidual.row Z j g y ∈ M := by
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨_,hn.2 g _ hx,(p j).equivariant g x⟩
  have ht : M = ⊤ := by
    apply (hs j M hM hi).resolve_left
    intro hz
    have hl : Exact.ann P Z B e ∅ < N :=
      Exact.ann_strict P Z B e (SiegelPowers.smaller P hc Z hm)
        (Finset.ssubset_insert (Finset.notMem_empty _))
    apply hl.not_ge
    intro x hx
    rw [← Exact.kernel P Z B e c p]
    change SiegelResidual.quotient P.factors Z B c e p x = 0
    have hx' : (p j).map x ∈ M := ⟨x,hx,rfl⟩
    rw [hz,Submodule.mem_bot] at hx'
    rw [Exact.singleton P Z B e c p j x hx,hx',Pi.single_zero]
  obtain ⟨x,hx,he⟩ := show v ∈ M by rw [ht]; exact Submodule.mem_top
  change (p j).map x = v at he
  exact ⟨x,(Exact.singleton P Z B e c p j x hx).trans (congrArg (Pi.single j) he)⟩

theorem onto :
    Function.Surjective (SiegelResidual.quotient P.factors Z B c e p) := by
  intro x
  change x ∈ (SiegelResidual.quotient P.factors Z B c e p).range
  rw [← Finset.univ_sum_single x]
  exact Submodule.sum_mem _ fun j _ ↦ onto_row P Z B e c p r hc hm hs j _

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
