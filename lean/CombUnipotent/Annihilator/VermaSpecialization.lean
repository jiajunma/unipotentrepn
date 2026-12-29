import CombUnipotent.Annihilator.VermaKernel
import CombUnipotent.Annihilator.PolynomialTuple
import CombUnipotent.Annihilator.DependentSpecialization

/-! # Specialization of a fixed relative weight without choosing a moving vector
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

open StringOperator Polynomial

set_option maxHeartbeats 600000 in
theorem primitive_specialize (μ ν δ : B.Weight) (t : ℕ → ℂ)
    (ht : Function.Injective t)
    (h : ∀ n, R.primitiveIn (μ + t n • ν) (μ + t n • ν - δ)) :
    R.primitiveIn μ (μ - δ) := by
  let : Finite (R.weightIndex δ) := R.finite_exponents R.positive_cartan δ
  let : Fintype (R.weightIndex δ) := Fintype.ofFinite _
  let f := fun z : ℂ ↦ R.raising (μ + z • ν) ∘ R.weightColumns (μ + z • ν) δ
  have hp (i : R.weightIndex δ)
      (L : Dual ℂ (R.positive → Multiset R.positive →₀ ℂ)) :
      ∃ p : ℂ[X], ∀ z, p.eval z = L (f z i) := by
    refine polynomial_tuple (fun z ↦ f z i) ?_ L
    intro a l
    obtain ⟨p,hp⟩ := R.coefficients_polynomial μ ν
      (D.gen (R.fixed_triple a).choose * word R.lower (R.multiplicities.symm i.val).toList) l
    exact ⟨p, fun z ↦ (hp z).trans (congrArg l (R.raising_column (μ + z • ν) δ i a).symm)⟩
  have hz := dependent_at_zero f hp t ht (fun n ↦ (R.primitive_dependent _ _).mp (h n))
  have he := (R.primitive_dependent (μ + (0 : ℂ) • ν) δ).mpr hz
  rwa [zero_smul, add_zero] at he

end BMSZ.Counting.Continuation.AV.Flag.Roots
