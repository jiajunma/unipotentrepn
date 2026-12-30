import CombUnipotent.LeviExtension.TransverseGraphCharacter
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.LeviExtension.EntryPolynomialTower

/-! # A ring character is determined by its constant and variable values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable {X : Type} [AddCommGroup X] [Module ℂ X]
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]


/-- A ring character is determined by its constant and variable values. -/
theorem transverse_ring_point
    (x : Ω ⊗[ℂ] X) (c : Ω)
    (f : MvPolynomial (Option (Dual ℂ X)) ℂ →+* Ω)
    (hconst : ∀ z : ℂ, f (MvPolynomial.C z) = algebraMap ℂ Ω z)
    (hc : f (MvPolynomial.X (none : Option (Dual ℂ X))) = c)
    (hx : ∀ l : Dual ℂ X, f (MvPolynomial.X (some l)) = read l x) :
    ∀ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      f p = MvPolynomial.aeval (totalValue x c) p := by
  intro p
  exact DFunLike.congr_fun (transverse_graph_character x c f hconst hc hx) p

end BMSZ.Theory.LeviExtension.Effective
