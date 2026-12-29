import CombUnipotent.Theory.SectionTwistEquiv
import CombUnipotent.Theory.OperatorAction
import CombUnipotent.Theory.WavefrontEvery
import CombUnipotent.Analysis.NativeRallisRange
import CombUnipotent.Analysis.IntegralCycleFamilyWeakCharacter

/-! # Transport of the target reading between full normalized section models -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.Symplectic RallisRange OrbitFibre
open Stabilizer.FamilyBounds hiding GroupOf

variable {A U S : ClassicalGroup} {b : Analysis.Kind} {xs ys : DualPart} {q : Signs}

open Analysis.StarExact.Decay Analysis.QuotientDual PolynomialImage
open Theory
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
open Analysis.OpenCell.Compact (Direction)
open Theory.InducedUnitary Theory.SmoothInduction
open Theory.WavefrontRow.Incidence.Germs (action)
open MeasureTheory

variable {L : Type} [Group L]
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
  {τ : L →* (E →L[ℂ] E)}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y] [T2Space Y]
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {Q : Subgroup U.G} {D : Decomposition Q U.dk}
  {M : InducedUnitary.Sections D (action τ) (action ρ)}

variable {L' : Type} [Group L']
  {E' : Type} [AddCommGroup E'] [Module ℂ E'] [TopologicalSpace E']
  [IsTopologicalAddGroup E'] [ContinuousSMul ℂ E'] [T2Space E']
  {τ' : L' →* (E' →L[ℂ] E')}
  {Y' : Type} [AddCommGroup Y'] [Module ℂ Y'] [TopologicalSpace Y']
  [IsTopologicalAddGroup Y'] [ContinuousSMul ℂ Y'] [T2Space Y']
  {ρ' : U.G →* (Y' →L[ℂ] Y')}
  {N : InducedUnitary.Sections D (action τ') (action ρ')}
  {δ : Bool}

/-- Normalized induction on the same parabolic is independent of the
full smooth realization. A determinant change on the inducing data
is allowed as well. The Levi representatives may differ by the
finite central identification. -/
theorem normalized_transfer (d : U.CoverData) {z : SYD.Cycle}
    (m : Full M {r | Direction r}) (n : Full N {r | Direction r})
    (c : Change M N (choice U δ))
    (ho : δ = true → U.sig.kind = .B ∨ U.sig.kind = .D)
    (hz : (Weak.actual d ys).has ρ z) :
    (Weak.actual d ys).has ρ' z := by
  obtain ⟨i⟩ := c.equivalence m n (Weak.unit U δ).cont (choice_square U δ) (fun _ e ↦ e)
  obtain ⟨v,hv,rfl⟩ := WavefrontRow.marked d ys hz
  have hw : (Weak.actual d ys).has ((Weak.unit U δ).twist ρ) (MYD.forget v) :=
    Weak.character d ys δ ho hv
  exact WavefrontRow.transfer d ys hw (GoodTower.equivalence i)
    (fun g y ↦ GoodTower.intertwines i g y)

/-- The identical model is a permissible comparison. -/
def unchanged_model (M : InducedUnitary.Sections D (action τ) (action ρ)) :
    Change M M (choice U false) where
  e := ContinuousLinearEquiv.refl ℂ E
  comm _ _ := one_smul ℂ _

end BMSZ.Homogeneous
