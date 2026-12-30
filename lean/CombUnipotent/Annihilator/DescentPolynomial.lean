import CombUnipotent.Annihilator.DescentAction
import CombUnipotent.Annihilator.DescentFactor
import CombUnipotent.Annihilator.Separate

/-! # Negation of the coherent element negates every numerator
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

theorem sign_numerator (w : R.weyl) (s : R.integralGroup lam)
    (hs : rightAction P c lam s (Z.irreducible P c lam w) = -Z.irreducible P c lam w)
    (d : ℕ) (ν : B.Weight) :
    Z.numerator P c lam w d ((s.val⁻¹).val ν) = -Z.numerator P c lam w d ν := by
  rw [← Z.numerator_action P c lam w s d ν,hs]
  exact LinearMap.congr_fun (map_neg (Z.matrix P c lam) (Z.irreducible P c lam w)) _

theorem positive_numerator (w : R.weyl) (a : R.positive) (ha : R.simpleIntegral lam a)
    (s : R.integralGroup lam) (hs : s.val = R.reflection a) (hw : w.val a.val ∈ R.positive)
    (d : ℕ) (ν : B.Weight) :
    Z.numerator P c lam w d ((s.val⁻¹).val ν) = -Z.numerator P c lam w d ν :=
  Z.sign_numerator P c lam w s ((Z.lemma_3_13_ii_iii P c lam a ha s hs w).mpr hw) d ν

/-- Compatibility with the original factorization predicate in 3.8. -/
theorem factor_sign_iff [BMSZ.LocalAssumptions.VermaNumbers Z]
    (w : R.weyl) (s : R.integralGroup lam)
    {l : B.h → ℂ} {p : B.Weight → ℂ} (hf : Z.Factors P c lam w l p) :
    (∀ ν, Z.numerator P c lam w (Z.order P c lam w) ((s.val⁻¹).val ν) =
      -Z.numerator P c lam w (Z.order P c lam w) ν) ↔
      ∀ ν, p ((s.val⁻¹).val ν) = -p ν := by
  obtain ⟨hl,_,_,_,_,_,he⟩ := hf
  exact Z.factor_sign P c lam w s _ l p hl he

end BMSZ.Counting.Continuation.AV.Standards
