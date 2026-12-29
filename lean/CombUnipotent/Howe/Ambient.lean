import CombUnipotent.Howe.ScalarGraph
import CombUnipotent.Theory.GoodIntegralOscillatorPhases
import CombUnipotent.Theory.GoodIntegralOscillatorCWAmbient

/-! # Restricted Howe theory on every phased ambient diagram -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
open BMSZ BMSZ.Theory BMSZ.Theory.GoodIntegral
open BMSZ.Analysis BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open OscillatorChoice OscillatorChoice.Rallis OscillatorChoice.Rallis.CW OscillatorChoice.Rallis.CW.Images
open scoped Classical

/-- The two actions agree on the original model. No choice of a rank chart is needed. -/
theorem ambient_fields {R : ClassicalGroup} (Q : GoodCoinvariant.Pair) (h : Q ∈ pairs R) :
  Q.Closed ∧ Q.Howe := by
  rcases h with ⟨A,U,S,l,m,n,d,p,rfl⟩
  let v := OscillatorChoice.standard p
  let i := ContinuousLinearEquiv.refl ℂ (Model n)
  constructor
  · apply OrdinaryPair.closed_of_filtered
    exact OrdinaryPair.filtered_of_matrix (ambient d p) (d.scalarPair v)
      i (fun g k x ↦ d.linear_op v g k x)
  · exact OrdinaryPair.howe_of_matrix (ambient d p) (d.scalarPair v)
      i (fun g k x ↦ d.linear_op v g k x)

/-- The compact multiplicity bound on every diagram, including ranks outside the scalar test list. -/
theorem ambient_multiplicity (R : ClassicalGroup) :
  LiftMultiplicity R := by
  intro A U S l m n d p
  let v := OscillatorChoice.standard p
  exact OrdinaryPair.finite (ambient d p)
    (OrdinaryPair.filtered_of_matrix (ambient d p) (d.scalarPair v)
      (ContinuousLinearEquiv.refl ℂ (Model n)) (fun g k x ↦ d.linear_op v g k x))

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
