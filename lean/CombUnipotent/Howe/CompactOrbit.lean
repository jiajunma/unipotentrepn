import CombUnipotent.Howe.CompactDetection
import CombUnipotent.Howe.NativeMotion

/-!
# Recovering matrix coordinates on a surjective orbit

A right inverse of a single Fock parameter reads every source
matrix from its orbit. All polynomial tests on inverse matrix
entries therefore come from a single evaluation of a translated
Fock polynomial.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.SectionTen.Moment BMSZ.Howe
open Fock Fock.Schrodinger MvPolynomial Module
open scoped Classical ComplexConjugate
namespace CompactOccurrence

variable {ι : Type} [Fintype ι]

theorem linear_polynomial (L : Module.Dual ℂ (ι → ℂ)) :
    ∃ p : Pol ι, ∀ z, eval z p = L z := by
  let e := Pi.basisFun ℂ ι
  refine ⟨∑ i, L (e i) • X i,fun z ↦ ?_⟩
  rw [map_sum]
  conv_rhs => rw [← e.sum_repr z]
  simp only [e,Pi.basisFun_repr,← C_mul',map_mul,eval_C,eval_X,map_sum,
    map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem polynomial_substitution {I : Type} (T : I → Module.Dual ℂ (ι → ℂ)) (p : Pol I) :
    ∃ q : Pol ι, ∀ z, eval z q = eval (fun i ↦ T i z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c,fun z ↦ by rw [eval_C,eval_C]⟩
  | add p q h g =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := g
    exact ⟨u+v,fun z ↦ by rw [map_add,map_add,hu,hv]⟩
  | mul_X p i h =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := linear_polynomial (T i)
    exact ⟨u*v,fun z ↦ by rw [map_mul,map_mul,hu,hv,eval_X]⟩

variable {S A : ClassicalGroup}
  {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (q : A.G → Module.End ℂ (ι → ℂ))
  (hq : ∀ g z, β (q g z) = (A.native.defining.data.rep g⁻¹).val.toLinearMap.comp (β z))

include hq in
theorem polynomial_orbit {z : ι → ℂ} (hs : Function.Surjective (β z))
    (p : Pol (Module.Dual ℂ (Module.End ℂ A.V))) :
    ∃ u : Pol ι, ∀ g, eval (q g z) u = eval (entries A g) p := by
  obtain ⟨R,hR⟩ := (β z).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let T : (ι → ℂ) →ₗ[ℂ] Module.End ℂ A.V :=
    ((LinearMap.llcomp ℂ A.V S.V A.V).flip R).comp β
  have he (g) : T (q g z) = (A.native.defining.data.rep g⁻¹).val.toLinearMap := by
    change (β (q g z)).comp R = _
    erw [hq,LinearMap.comp_assoc,hR,LinearMap.comp_id]
  obtain ⟨u,hu⟩ := polynomial_substitution (fun L : Module.Dual ℂ (Module.End ℂ A.V) ↦ L.comp T) p
  refine ⟨u,fun g ↦ ?_⟩
  rw [hu]
  simp only [LinearMap.comp_apply,he]
  rfl

end CompactOccurrence
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
