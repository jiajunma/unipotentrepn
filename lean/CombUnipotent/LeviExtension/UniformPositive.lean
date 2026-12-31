import CombUnipotent.LeviExtension.LatticeParameterKernel
import CombUnipotent.LeviExtension.LatticeTensorFormula
import CombUnipotent.LeviExtension.UniformExponent

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B C M U : Type} [CommRing A] [CommRing B] [CommRing C]
    [AddCommGroup M] [Module A M] [Module B M]
    [AddCommGroup U] [Module C U]
    {γ : A →+* B} {t : A} {J : Ideal A} {n : ℕ}

/-- The common exponent may be taken positive even for the zero module. -/
theorem uniform_positive (he : ∃ n : ℕ, J ^ n ≤ RingHom.ker γ ⊔ Ideal.span {t}) : ∃ n : ℕ, 0 < n ∧ J ^ n ≤ RingHom.ker γ ⊔ Ideal.span {t} := by
  obtain ⟨n, hn⟩ := he
  exact ⟨n + 1, Nat.succ_pos n, uniform_exponent hn (Nat.le_succ n)⟩

end BMSZ.Theory.LeviExtension.Effective
