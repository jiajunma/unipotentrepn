import CombUnipotent.Analysis.SharpTensor

/-! # Optimal order of the ambient integral lifting the trivial representation -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg Two QuotientDual
open Heisenberg.TensorIdentification ActualMargins
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)

attribute [local instance] CompletedTensor.polynormable Two.model_poly
variable {p q : Seminorm ℂ (CompletedTensor ℂ (Model n))} {c η : ℝ}
  (I : MatrixIntegral S.dg (coefficients (unitRep S) (LinearMap.mul ℂ ℂ))
    (fun g ↦ d.ambient.coeff (1,g)) p q c)

def ambientOrder (S A U : Signature) := reverseOrder S A U - U.dim

theorem ambient_integral (he : 0 < second S.sig A.sig U.sig) :
    ∃ p q c, ∃ I : MatrixIntegral S.dg (coefficients (unitRep S) (LinearMap.mul ℂ ℂ))
        (fun g ↦ d.ambient.coeff (1,g)) p q c,
      0 < c ∧ Projects d.ambient I (unitRep S) ∧
      QuotientDual.Paired ((Symplectic.target d.ambient).onQuotient I)
        ((Symplectic.target d.ambient).onRight I) (Pairing.reduce I.form) ∧
      Bounded R.native.geometry R.sig.kind.mult (ambientOrder S.sig A.sig U.sig) R.native.profile
        ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form) := by
  have h := cover_quotient d.D₀ (reverse_mult d).symm (unit_continuous S) (unit_bounded S)
    ((reverse_gap d).symm ▸ he)
  rwa [reverse_shift d] at h

theorem ambient_bound (he : 0 < second S.sig A.sig U.sig) :
    Bounded R.native.geometry R.sig.kind.mult (ambientOrder S.sig A.sig U.sig) R.native.profile
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨_,_,_,L,_,_,_,hL⟩ := ambient_integral d he
  rw [quotient_bound_iff _ _ _ R.native.hc.pos] at hL ⊢
  rwa [I.unique _ L.continuous_form L.formula] at hL

variable (z : d.Phases) (he : 0 < second S.sig A.sig U.sig)
  (hv : R.sig.p = R.sig.q ∨ ¬ unitaryGrade S.sig.kind)
  (hs : 0 < S.sig.rank) (ht : 0 < A.sig.rank)

include z he hv hs ht in
theorem ambient_greatest :
    IsGreatest {η | Bounded R.native.geometry R.sig.kind.mult η R.native.profile
      ((Symplectic.target d.ambient).onQuotient I) (Pairing.reduce I.form)}
      (ambientOrder S.sig A.sig U.sig) := by
  obtain ⟨X,hX⟩ := tensor_of_middle d z he
  refine ⟨ambient_bound d I he,fun η hη ↦ ?_⟩
  have h := reverse_optimal d.D d.src d.D' d.tgt (reverse_slice_integrable d X hX I)
    (fun x ↦ ((reverse_phase d z hv).absolute_eq x).le) (reverse_restrict d X hX I hη) hs ht
  exact le_sub_iff_add_le.mpr h

end BMSZ.Analysis.Sharp
