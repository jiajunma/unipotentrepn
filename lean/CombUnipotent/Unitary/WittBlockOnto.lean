import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Every ambient vector is described by its three coordinates. -/
theorem witt_onto : Function.Surjective (pack (m := m) g) := by
  intro y
  refine ⟨(fun i => y (Sum.inl i), fun i => y (Sum.inr (Sum.inl i)),
    fun i => y (Sum.inr (Sum.inr i))), ?_⟩
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    cases i with
    | inl i => rfl
    | inr i => rfl

end BMSZ.TypeA.Induction.Hermitian
