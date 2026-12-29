import CombUnipotent.AC.TraceIdentification
import CombUnipotent.Howe.TraceNilpotent

/-! # Power trace detection and the central reduction question -/

noncomputable section
namespace BMSZ.AC.PowerTraces
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit Symbols
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V}

/-- Issue 246 in the full endomorphism algebra. -/
def Detection (V : Type) [AddCommGroup V] [Module ℂ V] : Prop :=
  ∀ x : Module.End ℂ V, (∀ n : ℕ, LinearMap.trace ℂ V (x^(n+1)) = 0) → IsNilpotent x

theorem detection (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Detection V := by
  intro x ht
  apply Howe.Scale.zeroTraces.nilpotent
  rintro (_|n) hn _
  · exact (lt_irrefl _ hn).elim
  exact ht n

/-- Issue 249 for every two-sided ideal over the character, whether
or not that ideal is the annihilator of a simple module. -/
def CentralCone (Q : ClassicalSpace V) : Prop :=
  ∀ (χ : TypeAPacket.Character (algebra Q)) (J : TwoSidedIdeal (algebra Q)),
    TypeAPacket.Over χ J → ∀ ξ ∈ (enveloping (matrixLie Q)).variety J,
      IsNilpotent (ClassicalOrbit.matrix Q ξ)

end BMSZ.AC.PowerTraces
