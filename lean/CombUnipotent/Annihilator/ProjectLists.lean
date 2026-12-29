import CombUnipotent.Annihilator.EffectiveTranslation

/-! # Positive substitutions for arbitrary projected tensors
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Products
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q} {I : Type} {M : I → Fibre D.U}
    (P : Products T M) (c : Central R) (lam : B.Weight) (p : Q.Q) (f : T.F)

theorem project_lists :
    ∃ a : I → List I, ∀ i,
      project M (c.χ (lam+p.val)) (P.tensor f (irrBasis I i)) = classOf (a i) := by
  have h (i : I) : Genuine (irrBasis I)
      (project M (c.χ (lam+p.val)) (P.tensor f (irrBasis I i))) := by
    refine Genuine.preserves (b := irrBasis I) _ ?_ ?_
    · intro j
      rw [project_apply]
      split
      · exact Genuine.single _
      exact Genuine.zero
    · rw [tensor_irr]
      exact ⟨_, rfl⟩
  exact ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩

end BMSZ.Counting.Continuation.AV.Products
