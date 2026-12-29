import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeCyclic

/-! # Products of compressed tests remain in the simultaneous matrix span -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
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

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

namespace Hecke

open MatrixFamily

variable {J : Type} [Finite J] (a : Admitted R A) (φ : J → tests R)

/-- Convolution is used weakly, so the product remains in the span even
though no algebra structure on the chosen finite test list was given. -/
theorem compress_mul (j k : J) (g h : R.G) :
    WeakSum R.dg
      (fun y ↦ (φ k).val y • compress a φ (j,g*y*h))
      (compress a φ (j,g) * compress a φ (k,h)) := by
  apply WeakSum.endomorphism
  intro x L
  let u := operators A h x.val
  let H := (LinearMap.toContinuousLinearMap L).comp ((probe a φ j).comp (operators A g))
  have e (y : R.G) :
      L (((φ k).val y • compress a φ (j,g*y*h)) x) = (φ k).val y * H (A.act y u) := by
    rw [LinearMap.smul_apply,map_smul,smul_eq_mul,compress_apply]
    dsimp only
    rw [map_mul,map_mul]
    rfl
  simp only [e]
  exact ⟨(evaluation a (φ k)).integrable u H,((evaluation a (φ k)).value u H).symm⟩

variable {ι : Type} [Fintype ι] {π : ι → Theory.Action R.G}
    (q : ∀ i, Admitted R (π i))

def family (l : J × R.G) : Blocks (fun i ↦ ↥(image (q i) φ)) :=
  fun i ↦ compress (q i) φ l

theorem family_mul (l m : J × R.G) :
    family φ q l * family φ q m ∈ generated (family φ q) := by
  rcases l with ⟨j,g⟩
  rcases m with ⟨k,h⟩
  have H : WeakSum R.dg
      (fun y ↦ (φ k).val y • family φ q (j,g*y*h))
      (family φ q (j,g) * family φ q (k,h)) :=
    WeakSum.blocks fun i ↦ compress_mul (q i) φ j k g h
  exact H.mem _ fun y ↦ (generated _).smul_mem _ (generator_mem _ _)

end Hecke
end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
