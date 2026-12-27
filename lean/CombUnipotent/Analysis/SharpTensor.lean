import CombUnipotent.Analysis.SharpSpace

/-! # A pure tensor on the integral lift to the large group -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg Two QuotientDual
open Heisenberg.TensorIdentification ActualMargins
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)

attribute [local instance] CompletedTensor.polynormable Two.model_poly
variable (X : Product l m ≃L[ℂ] Model n) (hX : Splits X d.ambient d.first d.second d.j d.ι)
  {p q : Seminorm ℂ (CompletedTensor ℂ (Model n))} {c η : ℝ}
  (I : MatrixIntegral S.dg (coefficients (unitRep S) (LinearMap.mul ℂ ℂ))
    (fun g ↦ d.ambient.coeff (1,g)) p q c)

def pairVector (l m : ℕ) : Product l m := pureTensor (Vacuum.vector l) (Vacuum.vector m)

include hX in
theorem reverse_slice_eq (x : A.G) :
    reverseSlice d.first d.second x = fun g ↦
      coefficients (unitRep S) (LinearMap.mul ℂ ℂ) g 1 1 *
      d.ambient.coeff (1,g) (d.ambient.move.left (d.j x) (X (pairVector l m)))
        (dual X (pairVector l m)) := by
  funext g
  have hu : coefficients (unitRep S) (LinearMap.mul ℂ ℂ) g 1 1 = 1 :=
    congrFun (unit_value S) g
  rw [hu,one_mul,← d.ambient.move.first,reverseSlice]
  exact (hX.first x g (Vacuum.vector l) (Vacuum.vector m) (Vacuum.vector l) (Vacuum.vector m)).symm

include hX I in
theorem reverse_slice_integrable (x : A.G) :
    Integrable (reverseSlice d.first d.second x) S.dg := by
  rw [reverse_slice_eq d X hX]
  exact I.integrable _ _ _ _

include hX in
theorem reverse_coefficient (x : A.G) :
    Pairing.reduce I.form (((Symplectic.target d.ambient).onQuotient I) (d.j x)
        (I.form.ker.mkQ (pureTensor 1 (X (pairVector l m)))))
      (I.form.flip.ker.mkQ (pureTensor 1 (dual X (pairVector l m)))) =
    reverseAverage d.first d.second x := by
  rw [Positive.Target.onQuotient_mk,Pairing.reduce_mk,Positive.Target.onTensor_pure,
    I.formula,reverseAverage,reverse_slice_eq d X hX]
  rfl

include hX in
theorem reverse_restrict (hb : Bounded R.native.geometry R.sig.kind.mult η R.native.profile
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form)) :
    Upper A (η+U.sig.dim) (reverseAverage d.first d.second) := by
  have h := upper_of_bounded hb (I.form.ker.mkQ (pureTensor 1 (X (pairVector l m))))
    (I.form.flip.ker.mkQ (pureTensor 1 (dual X (pairVector l m))))
  have he := Upper.restrict d h
  simpa only [reverse_coefficient d X hX I] using he

end BMSZ.Analysis.Sharp
