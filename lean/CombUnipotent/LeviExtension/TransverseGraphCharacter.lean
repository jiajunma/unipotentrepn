import CombUnipotent.LeviExtension.TransverseGraphEntry
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.LeviExtension.EntryPolynomialTower

/-! # A character agreeing on constants and variables is polynomial evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable {X : Type} [AddCommGroup X] [Module ℂ X]
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]


/-- A character agreeing on constants and variables is polynomial evaluation. -/
theorem transverse_graph_character (x : Ω ⊗[ℂ] X) (c : Ω)
    (f : MvPolynomial (Option (Dual ℂ X)) ℂ →+* Ω)
    (hconst : ∀ z : ℂ, f (MvPolynomial.C z) = algebraMap ℂ Ω z)
    (hc : f (MvPolynomial.X (none : Option (Dual ℂ X))) = c)
    (hx : ∀ l : Dual ℂ X, f (MvPolynomial.X (some l)) = read l x) :
    f = (MvPolynomial.aeval (totalValue x c)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simpa using hconst z
  · intro i
    simpa using transverse_graph_entry x c f hc hx i

end BMSZ.Theory.LeviExtension.Effective
