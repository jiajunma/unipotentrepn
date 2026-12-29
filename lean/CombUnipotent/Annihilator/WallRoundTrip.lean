import CombUnipotent.Annihilator.WallScalarBasis

/-! # The round trip acts by the number of returning weights
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem round_trip (lam : B.Weight) (p q : Q.Q) (A E : End ℂ (KGroup I))
    (l : List Q.Q)
    (ha : ∀ u : R.weyl,
      A (Z.verma (u.val (lam+p.val))) = Z.verma (u.val (lam+q.val)))
    (hw : ∀ β ∈ l, ∃ w : R.weyl, w.val (lam+p.val) = lam+q.val+β.val ∧
      w.val (lam+q.val) = lam+q.val)
    (he : ∀ u : R.weyl, E (Z.verma (u.val (lam+q.val))) =
      (l.map (fun β ↦ Z.verma (u.val (lam+q.val+β.val)))).sum) (u : R.weyl) :
    A (E (irrBasis I (Z.label (u.val (lam+q.val))))) =
      l.length • irrBasis I (Z.label (u.val (lam+q.val))) := by
  refine Z.scalar_on_simples (lam+q.val) (A.comp E) l.length ?_ u
  intro v
  rw [LinearMap.comp_apply, he, map_list_sum, List.map_map]
  let y := Z.verma (v.val (lam+q.val))
  let x (β : Q.Q) := A (Z.verma (v.val (lam+q.val+β.val)))
  have h : ∀ β ∈ l, x β = y := by
    intro β hβ
    obtain ⟨w, e, hw'⟩ := hw β hβ
    have eq := ha (v*w)
    change A (Z.verma (v.val (w.val (lam+p.val)))) =
      Z.verma (v.val (w.val (lam+q.val))) at eq
    rw [e, hw'] at eq
    exact eq
  suffices ∀ k : List Q.Q, (∀ β ∈ k, x β = y) → (k.map x).sum = k.length • y from this l h
  intro k
  induction k with
  | nil => simp
  | cons β k ih =>
    intro hk
    rw [List.map_cons, List.sum_cons, List.length_cons, succ_nsmul,
      hk β (by simp), ih (fun i hi ↦ hk i (List.mem_cons_of_mem β hi)), add_comm]

end BMSZ.Counting.Continuation.AV.Standards
