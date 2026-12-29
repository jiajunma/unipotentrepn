import CombUnipotent.Annihilator.ProjectAway
import CombUnipotent.Annihilator.ProjectOnto

/-! # A weight expansion after projection for any coherent family
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Products
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q} {I : Type} {M : I → Fibre D.U}
    (P : Products T M) (c : Central R) (lam : B.Weight) (q p : Q.Q) (f : T.F)

theorem project_weights (live : ∀ i, Nontrivial (M i).V)
    (x : Coh (P.system c.χ lam)) :
    project M (c.χ (lam+p.val)) (P.tensor f (x.val q)) =
      (((T.weights f).filter (fun β ↦ c.χ (lam + q.val + β.val) = c.χ (lam+p.val))).map
        (fun β ↦ x.val (q+β))).sum := by
  have ht : P.tensor f (x.val q) = ((T.weights f).map (fun β ↦ x.val (q+β))).sum :=
    x.prop.2 f q
  let a (β : Q.Q) := c.χ (lam + q.val + β.val) = c.χ (lam+p.val)
  rw [ht, map_multiset_sum, Multiset.map_map]
  conv_lhs => rw [← Multiset.filter_add_not a (T.weights f), Multiset.map_add, Multiset.sum_add]
  exact (congrArg₂ (· + ·) (P.project_on c lam q p f x)
    (P.project_off c lam q p f live x)).trans (add_zero _)

end BMSZ.Counting.Continuation.AV.Products
