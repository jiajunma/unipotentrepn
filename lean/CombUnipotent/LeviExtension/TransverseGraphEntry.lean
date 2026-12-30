import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.LeviExtension.EntryPolynomialTower

/-! # The ring homomorphism agrees with totalValue on every optional variable -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable {X : Type} [AddCommGroup X] [Module ℂ X]
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]


/-- The ring homomorphism agrees with totalValue on every optional variable. -/
theorem transverse_graph_entry (x : Ω ⊗[ℂ] X) (c : Ω)
    (f : MvPolynomial (Option (Dual ℂ X)) ℂ →+* Ω)
    (hc : f (MvPolynomial.X none) = c)
    (hx : ∀ l : Dual ℂ X, f (MvPolynomial.X (some l)) = read l x) :
    ∀ i : Option (Dual ℂ X), f (MvPolynomial.X i) = totalValue x c i := by
  intro i
  cases i with
  | none =>
      rw [hc]
      rfl
  | some l =>
      rw [hx l]
      rfl

end BMSZ.Theory.LeviExtension.Effective
