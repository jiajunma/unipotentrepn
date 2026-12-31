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

/-- A single exponent suffices for any finite family of kernels with the same time parameter. -/
theorem uniform_family {ι : Type} [Fintype ι] (f : ι → A →+* B)
    (hf : ∀ i, ∃ m : ℕ, J ^ m ≤ RingHom.ker (f i) ⊔ Ideal.span {t}) :
    ∃ n : ℕ, ∀ i, J ^ n ≤ RingHom.ker (f i) ⊔ Ideal.span {t} := by
  classical
  choose m hm using hf
  refine ⟨Finset.univ.sup m, fun i => ?_⟩
  exact uniform_exponent (γ := f i) (hm i)
    (Finset.le_sup (Finset.mem_univ i))

end BMSZ.Theory.LeviExtension.Effective
