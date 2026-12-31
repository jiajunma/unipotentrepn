import CombUnipotent.LeviExtension.CartanLayerLength
import CombUnipotent.LeviExtension.LatticeTensorTransfer

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra A B] [Module A M]

/-- Transfer the power of the support ideal to the final scalar ring. -/
theorem lattice_tensor_power {t : A} {J : Ideal A} {n : ℕ}
    (h : J ^ n ≤ Module.annihilator A M ⊔ Ideal.span {t}) :
    (Ideal.map (algebraMap A B) J) ^ n ≤
      Module.annihilator B ((B ⊗[A] M) ⧸
        ((algebraMap A B t) • (⊤ : Submodule B (B ⊗[A] M)))) := by
  rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  exact h.trans (lattice_tensor_transfer (M := M) t)

end BMSZ.Theory.LeviExtension.Effective
