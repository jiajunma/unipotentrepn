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

/-- Lift a finite basis of a localization to one principal open. -/
theorem generic_lift [Module.FinitePresentation A M] (U : Submonoid A) (d : ℕ)
    (b : Basis (Fin d) (Localization U) (LocalizedModule U M)) :
    ∃ r ∈ U, Nonempty (Basis (Fin d) (Localization.Away r) (LocalizedModule.Away r M)) := by
  obtain ⟨r, hr, b', _⟩ :=
    Module.FinitePresentation.exists_basis_localizedModule_powers U
      (LocalizedModule.mkLinearMap U M) (Localization U) b
  exact ⟨r, hr, ⟨b'⟩⟩

end BMSZ.Theory.LeviExtension.Effective
