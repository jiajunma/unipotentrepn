import CombUnipotent.LeviExtension.PencilBlockRight
import CombUnipotent.LeviExtension.PencilBlockLeft
import CombUnipotent.LeviExtension.PencilBlockResidual

/-! # Assemble the two eigenvectors and the shortened string -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]

/-- Assemble the two eigenvectors and the shortened string. -/
def pencilBlockMatrix (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ) :
    (U × U) × (Fin n → U) →ₗ[ℂ] V :=
  ((pencilBlockRight X e n z).coprod (pencilBlockLeft X e n z)).coprod
    (∑ j : Fin n, (pencilBlockResidual X e n z j).comp (LinearMap.proj j))

end BMSZ.Theory.LeviExtension.Effective
