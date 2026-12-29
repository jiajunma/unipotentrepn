import CombUnipotent.Annihilator.IsolatingWeight

/-! # Weights outside the chosen central character
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Products
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q} {I : Type} {M : I → Fibre D.U}
    (P : Products T M) (c : Central R) (lam : B.Weight) (q p : Q.Q) (f : T.F)

theorem project_off (live : ∀ i, Nontrivial (M i).V) (x : Coh (P.system c.χ lam)) :
  (((T.weights f).filter (fun β ↦ ¬ c.χ (lam + q.val + β.val) = c.χ (lam+p.val))).map
    (fun β ↦ Products.project M (c.χ (lam+p.val)) (x.val (q+β)))).sum = 0 := by
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp ha
  have hne := (Multiset.mem_filter.mp hβ).2
  apply Products.project_kill M _ live _ _ (x.prop.1 (q+β))
  intro h
  apply hne
  simpa [add_assoc] using h.symm

end BMSZ.Counting.Continuation.AV.Products
