import CombUnipotent.Annihilator.SingularEvaluation
import CombUnipotent.Annihilator.TranslationReduction

/-! # Counting 3.15 from one regular dominant value
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

/-- A single regular dominant value determines the value at every
dominant wall. The descent test is the root convention in 3.13(iii). -/
theorem lemma_3_15_full (u : R.weyl) (x : Coh (P.system c.χ lam)) (p : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hp : R.DominantWeight (lam+p.val))
    (hx : x.val p = Z.simple (u.val (lam+p.val)))
    (q : Q.Q) (hq : R.DominantWeight (lam+q.val)) :
    x.val q = if Disjoint (R.descents lam u) (Q.wall lam q : Set _)
      then Z.simple (u.val (lam+q.val)) else 0 := by
  have e : x = Z.irreducible P c lam u := by
    apply (Z.regular_unconditional P c lam p hr).1
    exact Subtype.ext (hx.trans (Z.eq_3_5_full P c lam u p hr hp).symm)
  rw [e,Z.lemma_3_15 P c lam q hq]

/-- One basis works simultaneously over all dominant parameters of
the lattice coset, including the fully singular ones. -/
theorem jantzen_basis :
    ∃ b : Basis R.weyl ℂ (Coh (P.system c.χ lam)), ∀ (u : R.weyl) (q : Q.Q),
      R.DominantWeight (lam+q.val) →
        (b u).val q = if Disjoint (R.descents lam u) (Q.wall lam q : Set _)
          then Z.simple (u.val (lam+q.val)) else 0 :=
  ⟨Z.irreducible P c lam,fun u q hq ↦ Z.lemma_3_15 P c lam q hq u⟩

end BMSZ.Counting.Continuation.AV.Standards
