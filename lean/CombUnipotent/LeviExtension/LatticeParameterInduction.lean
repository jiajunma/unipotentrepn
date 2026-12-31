import CombUnipotent.LeviExtension.LatticeParameterAdd
import CombUnipotent.LeviExtension.LatticeParameterScalar
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Induct on span membership to obtain the required power -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] {γ : A →+* B} {t : A}
    {P : Submodule A M} {x y : M} {S : Set M}

/-- Induct on span membership to obtain the required power. -/
theorem lattice_parameter_induction (h : ∀ (a : A) (x : M), a • x = γ a • x) (hS : S ⊆ (P : Set M)) (hd : ∀ b : B, ∃ k : ℕ, ∃ a : A, b * (γ t) ^ k = γ a) (hx : x ∈ Submodule.span B S) : ∃ n : ℕ, t ^ n • x ∈ P := by
  refine Submodule.span_induction (motive := fun y _ => ∃ n : ℕ, t ^ n • y ∈ P)
    (fun y hy => ⟨0, by simpa using hS hy⟩) ⟨0, by simp⟩ ?_ ?_ hx
  · intro y z _ _ hy hz
    exact lattice_parameter_add hy hz
  · intro b y _ hy
    exact lattice_parameter_scalar h hd b hy

end BMSZ.Theory.LeviExtension.Effective
