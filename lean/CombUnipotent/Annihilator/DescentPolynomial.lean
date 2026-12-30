import CombUnipotent.Annihilator.DescentAction
import CombUnipotent.Annihilator.DescentFactor
import CombUnipotent.Annihilator.DescentMinimal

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

/-- A single degree works for every factorization with nonzero left
factor.  This statement also applies if the coset misses the wall. -/
theorem factor_sign_iff (w : R.weyl) :
    ∃ d < Nat.card R.weyl, Z.FirstDegree P c lam w d ∧
      ∀ (s : R.integralGroup lam) (l : B.h → ℂ) (p : B.Weight → ℂ), l ≠ 0 →
        (∀ x ν, Z.numerator P c lam w d ν x = l x * p ν) →
        ((∀ ν, Z.numerator P c lam w d ((s.val⁻¹).val ν) =
          -Z.numerator P c lam w d ν) ↔ ∀ ν, p ((s.val⁻¹).val ν) = -p ν) := by
  obtain ⟨d,hd,h⟩ := Z.first_degree_full P c lam w
  exact ⟨d,hd,h,fun s l p hl hf ↦ Z.factor_sign P c lam w s d l p hl hf⟩

end BMSZ.Counting.Continuation.AV.Standards
