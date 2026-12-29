import CombUnipotent.AC.ShiftSections

/-! # Comparing polynomial actions along a shifted filtered map -/

noncomputable section
namespace BMSZ.AC.Symbols
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V W X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {S : Layers W Y} {F : Layers V X}

namespace Shift
variable {f : Y →ₗ[ℂ] X} {k : ℕ} (h : Shift S F k f)
  (σ : Coordinate W → Coordinate V)
  (ha : ∀ i n y, y ∈ S.space n →
    f (S.act i y) - F.act (σ i) (f y) ∈ F.space (k+n))

include ha

theorem generator (i : Coordinate W) (z : S.Gr) :
    h.graded ((MvPolynomial.X i : Poly W) • z) =
      (MvPolynomial.X (σ i) : Poly V) • h.graded z := by
  refine BMSZ.AC.by_terms (F := S) (P := fun z ↦ h.graded ((MvPolynomial.X i : Poly W) • z) =
    (MvPolynomial.X (σ i) : Poly V) • h.graded z) ?_ ?_ ?_ z
  · simp
  · intro x y hx hy
    rw [smul_add,map_add,hx,hy,map_add,smul_add]
  intro n y
  rw [← S.term_act,h.term,h.term,← F.term_act,← sub_eq_zero]
  refine (map_sub (F.term (k+n+1)) _ _).symm.trans ?_
  exact F.term_zero (k+n) _ (ha i n _ y.prop)

/-- Polynomial functoriality allows a change of the set of variables.
Only equality of the leading operators is required. -/
theorem polynomial (p : Poly W) (z : S.Gr) :
    h.graded (p • z) = MvPolynomial.rename σ p • h.graded z := by
  induction p using MvPolynomial.induction_on generalizing z with
  | C c =>
    rw [MvPolynomial.rename_C,← MvPolynomial.algebraMap_eq,← MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,map_smul]
  | add _ _ e d => rw [map_add,add_smul,map_add,add_smul,e,d]
  | mul_X _ i e => rw [map_mul,MvPolynomial.rename_X,mul_smul,mul_smul,e,h.generator σ ha]

end Shift

end BMSZ.AC.Symbols
