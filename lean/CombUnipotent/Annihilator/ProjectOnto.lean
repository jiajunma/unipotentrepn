import CombUnipotent.Annihilator.IsolatingWeight

/-! # Every weight in the chosen block survives projection
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Products
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q} {I : Type} {M : I → Fibre D.U}
    (P : Products T M) (c : Central R) (lam : B.Weight) (q p : Q.Q) (f : T.F)

theorem project_on (x : Coh (P.system c.χ lam)) :
  (((T.weights f).filter (fun β ↦ c.χ (lam + q.val + β.val) = c.χ (lam+p.val))).map
    (fun β ↦ Products.project M (c.χ (lam+p.val)) (x.val (q+β)))).sum =
  (((T.weights f).filter (fun β ↦ c.χ (lam + q.val + β.val) = c.χ (lam+p.val))).map
    (fun β ↦ x.val (q+β))).sum := by
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro β hβ
  have hχ := (Multiset.mem_filter.mp hβ).2
  have h' : c.χ (lam + (q + β).val) = c.χ (lam + p.val) := by
    simpa [add_assoc] using hχ
  rw [← h']
  exact Products.project_keep _ _ _ (x.prop.1 (q + β))

end BMSZ.Counting.Continuation.AV.Products
