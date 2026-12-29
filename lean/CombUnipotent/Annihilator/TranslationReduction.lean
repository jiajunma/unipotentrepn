import CombUnipotent.Annihilator.RegularComparison
import CombUnipotent.Annihilator.HighestProofs
import CombUnipotent.Annihilator.IsolatingWeight

/-! # Regular dominant translation and the simultaneous simple basis -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}


attribute [local instance] Flag.Roots.centre_input Tensors.finite_input Standards.highest_input

namespace Standards
variable (Z : Standards R Y)

/-- Composition numbers agree for every integral displacement allowed by
the two dominance and regularity requirements. -/
theorem regular_translation : Z.RegularTranslation := by
  let T := finiteFactors R.fullWeights
  obtain ⟨P⟩ := T.products (R.finite_highest Y R.centre_orbits)
  have hi := T.isolating R.canonical
  intro μ ν hd hμ dμ hν dν u v
  let p : R.fullWeights.Q := ⟨ν-μ,hd⟩
  have hp : μ+p.val = ν := add_sub_cancel _ _
  have hz : μ+(0 : R.fullWeights.Q).val = μ := add_zero _
  have e := Z.mult_of_isolating P R.canonical μ hi 0 p (by rwa [hz]) (by rwa [hz])
    (by rwa [hp]) (by rwa [hp]) u v
  rwa [hp,hz] at e

variable (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

theorem eq_3_5_full (u : R.weyl) (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) :
    (Z.irreducible P c lam u).val q = Z.simple (u.val (lam+q.val)) :=
  Z.eq_3_5_of_isolating P c lam (T.isolating c) u q hr hd

theorem unique_3_5_full (u : R.weyl) (x : Coh (P.system c.χ lam))
    (hx : ∀ q : Q.Q, R.RegularWeight (lam+q.val) → R.DominantWeight (lam+q.val) →
      x.val q = Z.simple (u.val (lam+q.val))) :
    x = Z.irreducible P c lam u := by
  obtain ⟨q,hr,hd⟩ := Q.regular lam R.root_geometry
  apply (Z.regular_unconditional P c lam q hr).1
  exact Subtype.ext ((hx q hr hd).trans (Z.eq_3_5_full P c lam u q hr hd).symm)

theorem direct_full (u v : R.weyl) (q : Q.Q)
    (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val)) :
    (Z.irreducible P c lam).coord v ((Z.basis P c lam).b u) =
      (Z.mult (lam+q.val) u v : ℂ) := by
  let h := Q.regular lam R.root_geometry
  rw [Z.direct,Z.regular_translation _ _ _ h.choose_spec.1 h.choose_spec.2 hr hd u v]
  apply Q.integral
  rw [add_sub_add_left_eq_sub]
  exact Q.Q.sub_mem q.prop h.choose.prop

end Standards
end BMSZ.Counting.Continuation.AV
