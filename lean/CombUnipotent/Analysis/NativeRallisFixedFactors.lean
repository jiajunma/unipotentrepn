import CombUnipotent.Analysis.NativeRallisFlagFactors

/-! # The scalar factors on the prescribed blocks -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}


open OscillatorChoice.Rallis Family Family.SiegelFactors
open StarExact StarExact.IntegralTests QuotientDual Topology
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv


namespace Fixed
variable (Z : Fixed s xs q A U R)


def change : SiegelSeed.Move Z.chart Z.refFactors.chart :=
  Classical.choice (SiegelSeed.Move.exists_move _ _)

def factors : Z.family.SiegelFactors :=
  SiegelSeed.transport Z.refFactors Z.chart
    (SiegelCharacter.ambient_positive Z.aux (Submodule.zero_mem _) Z.refFamily Z.index)
    Z.change

theorem prescribed :
    Z.factors.series = Z.series ∧ Function.Injective Z.factors.ψ ∧
      ∀ j, Z.chart.frame.native.Natural (Z.factors.ψ j) ∧
        Nonempty (ScalarSection Z.chart (Z.factors.ψ j) (Z.series j)) :=
  ⟨rfl,Z.factors.distinct,fun j ↦ ⟨Z.factors.natural j,⟨Z.factors.normalized j⟩⟩⟩

end Fixed
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
