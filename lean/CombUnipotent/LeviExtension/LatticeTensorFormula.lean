import CombUnipotent.LeviExtension.CartanLayerLength
import CombUnipotent.LeviExtension.LatticeTensorPower

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra A B] [Module A M]

/-- The extended support ideal acts nilpotently on the special fibre. -/
theorem lattice_tensor_formula {t : A} {J : Ideal A} {n : ℕ} (h : J ^ n ≤ Module.annihilator A M ⊔ Ideal.span {t}) : (Ideal.map (algebraMap A B) J) ^ n • (⊤ : Submodule B ((B ⊗[A] M) ⧸ ((algebraMap A B t) • (⊤ : Submodule B (B ⊗[A] M))))) = ⊥ := by
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
  exact lattice_tensor_power (M := M) h

end BMSZ.Theory.LeviExtension.Effective
