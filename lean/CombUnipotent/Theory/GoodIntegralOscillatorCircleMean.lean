import CombUnipotent.Theory.GoodIntegralOscillatorCircleKernel

/-! # Vanishing of the compact average on the upper image -/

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


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

variable (P : SiegelProblem) (hc : P.s = .Cstar) (hk : P.xs.sum = 2)

open StarExact.IntegralTests
open SiegelResidual (chart)
variable (p : (∀ i, P.family.space i) →L[ℂ] (SiegelResidual.factor P.factors).X)
  (hp : Function.Injective p)
  (he : ∀ g x, p (piAct P.family.action g x) = (SiegelResidual.factor P.factors).τ g (p x))

include hc hk he

theorem zero_mean : p.range ≤ (SiegelCharacter.average (chart P.factors)).ker := by
  rintro _ ⟨x,rfl⟩
  let T (a : P.R.native.K) := CW.upperAction P.family (P.R.native.K.subtype a)
  let L := SiegelCharacter.average (chart P.factors)
  let : UniformSpace (∀ i, P.family.space i) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (∀ i, P.family.space i) := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := (CW.upper_module P.family).frechet
  change L (p x) = 0
  apply SiegelRankOne.descends T (CW.upper_module P.family).compact _ _ (L.comp p) x
  · intro a
    change L (p (piAct P.family.action a.val x)) = L (p x)
    rw [he]
    have hn := P.factors.natural (Family.SiegelFactors.first P.s)
    have ht := (SiegelCharacter.boundary _ P.setup (Submodule.zero_mem _) hn hc hk).2
    exact SiegelCharacter.average_invariant (chart P.factors) hn.continuous ht _ _
  · intro a b y
    simp only [T,map_mul]
    rfl
  intro y hy
  funext i
  exact no_fixed_quotient P.family P.setup hc hk i (SiegelRankOne.plain P hc hk) _
    (fun a ↦ congrFun (hy a) i)

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
