import CombUnipotent.Cartans.RealFrameQImaginary

/-! # Actual stabilizer and sign coincide with the finite paired induction data -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Cartans
variable {t s r n : ℕ} {J N K L W Z : Type} [Fintype J] [Fintype N] [Group L] [Group W]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {M : Model (J ⊕ N) K L t s r} {o : I t s r ≃ Fin n}

theorem Marked.entry_eq (x : Marked C M (letters J N K) o) (h : x.read = 1)
    (χ : L →* ℂ) (hc : ∀ z, χ z * χ z = 1) (S : Z → Line W)
    (hq : ∀ z x, (S z).sign x * (S z).sign x = 1)
    (z : Z) (P : Physical J N M.φ χ (S z)) :
    x.entry h P.into χ hc = Entry.finite S hq z := by
  apply Entry.ext ((x.stab_eq h P.into).trans P.subgroup)
  intro u v hu
  let f := Rows.index S z
  let a := f.symm v
  have ha : (S z).incl a = u.val :=
    (congrArg Subtype.val (f.apply_symm_apply v)).trans hu.symm
  have hb : block (letters J N K) (P.into ((S z).incl a)) =
      realMap _ M.φ (x.returning h P.into u) := by
    rw [ha]
    exact x.returning_eq _ _ _
  exact (P.return_sign M.compact_injective a _ hb).symm

end BMSZ.Counting.CartanQ.Langlands
