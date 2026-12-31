import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- Read a basis of a localized module on the corresponding tensor product. -/
theorem generic_chart (r : A) (d : ℕ)
    (b : Basis (Fin d) (Localization.Away r) (LocalizedModule.Away r M)) :
    Nonempty (Basis (Fin d) (Localization.Away r) ((Localization.Away r) ⊗[A] M)) := by
  exact ⟨b.map (LocalizedModule.equivTensorProduct (Submonoid.powers r) M)⟩

end BMSZ.Theory.LeviExtension.Effective
