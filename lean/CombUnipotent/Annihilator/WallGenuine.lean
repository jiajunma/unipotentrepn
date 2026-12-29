import CombUnipotent.Annihilator.WallSubstitutions

/-! # Translation on every regular simple label with no external tensor data
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

/-- The same positive substitution works in every row, even over a singular
point. This statement does not yet specify which lifts survive. -/
theorem wall_factors (Q : R.Lattice) (lam : B.Weight) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (hd : R.DominantWeight (lam+q.val)) :
    ∃ a : I → List I, (∀ u : R.weyl, ((Z.factors (u.val (lam+p.val))).flatMap a).Perm
      (Z.factors (u.val (lam+q.val)))) ∧ ∀ u : R.weyl,
        a (Z.label (u.val (lam+p.val))) = [] ∨
        a (Z.label (u.val (lam+p.val))) = [Z.label (u.val (lam+q.val))] := by
  have := R.finite_weyl
  let : Fintype R.weyl := Fintype.ofFinite _
  let T := finiteFactors Q
  obtain ⟨P⟩ := T.products (R.finite_highest Y R.centre_orbits)
  exact Z.wall_substitutions P R.canonical lam p q hr hdp hd

end BMSZ.Counting.Continuation.AV.Standards
