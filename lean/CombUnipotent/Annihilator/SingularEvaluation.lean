import CombUnipotent.Annihilator.WallLift
import CombUnipotent.Annihilator.SimpleFamily

/-! # Counting 3.15 by reading the surviving columns of the direct matrix -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [W : BMSZ.LocalAssumptions.WallNumbers Z Q]

include W H in
/-- A live coordinate at the wall is a single regular coordinate. -/
theorem atWall_coord (q : Q.Q) (hd : R.DominantWeight (lam+q.val))
    (v : R.weyl) (hv : Disjoint (R.descents lam v) (Q.wall lam q : Set _)) :
    Z.read P c lam q v = (Z.irreducible P c lam).coord v := by
  rw [irreducible,Z.atRegular_coord]
  exact Z.read_equal P c lam q _ v (W.column lam _ _
    (Q.regular lam R.root_geometry).choose_spec.1 (Q.regular lam R.root_geometry).choose_spec.2 hd v hv)

omit W in
include H A in
/-- The simple classes at the wall are indexed without repetitions by
the live Weyl labels. -/
theorem live_labels (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (i : I)
    (hi : Generalized (c.χ (lam+q.val)) (Y.obj i)) :
    ∃! v : R.weyl, Disjoint (R.descents lam v) (Q.wall lam q : Set _) ∧
      Z.label (v.val (lam+q.val)) = i := by
  obtain ⟨μ,rfl⟩ := (H.classification c).1.2 i
  have he := hi.unique ((H.classification c).2 μ) (Y.simple _).1
  obtain ⟨w,rfl⟩ := (A.centre.2 c _ μ).mp he
  simp_rw [(H.classification c).1.1.eq_iff]
  exact Standards.wall_lift Q lam q hd w

omit W in
include H A in
theorem simple_block (q : Q.Q) (u : R.weyl) :
    Z.simple (u.val (lam+q.val)) ∈ Products.block Y.obj (c.χ (lam+q.val)) := by
  rw [(A.centre.2 c (lam+q.val) _).mpr ⟨u,rfl⟩]
  exact basic _ ((H.classification c).2 _)

include W H in
/-- The version of 3.15 with τ written as the positive-root test (3.13 iii). -/
theorem lemma_3_15 (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u : R.weyl) :
    (Z.irreducible P c lam u).val q =
      if Disjoint (R.descents lam u) (Q.wall lam q : Set _)
        then Z.simple (u.val (lam+q.val)) else 0 := by
  let a := Z.irreducible P c lam
  let b := irrBasis I
  let s := {i | Generalized (c.χ (lam+q.val)) (Y.obj i)}
  apply b.ext_elem_iff.mpr
  intro i
  by_cases h : i ∈ s
  · obtain ⟨v,⟨hv,rfl⟩,hv'⟩ := Z.live_labels c lam q hd i h
    change Z.read P c lam q v (a u) = _
    rw [Z.atWall_coord P c lam q hd v hv]
    change a.repr (a u) v = _
    rw [Basis.repr_self_apply]
    by_cases hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _)
    · rw [ite_eq_left hu,simple]
      change _ = (irrBasis I).repr (irrBasis I _) _
      rw [Basis.repr_self_apply]
      have e : Z.label (u.val (lam+q.val)) = Z.label (v.val (lam+q.val)) ↔ u = v :=
        ⟨fun e ↦ hv' _ ⟨hu,e⟩,fun e ↦ by rw [e]⟩
      simp only [e]
    · have e : u ≠ v := fun e ↦ hu (e.symm ▸ hv)
      rw [ite_eq_right hu,ite_eq_right e,map_zero]
      rfl
  · have h1 : (a u).val q ∈ basal b s := (a u).prop.1 q
    have h2 : (if Disjoint (R.descents lam u) (Q.wall lam q : Set _)
        then Z.simple (u.val (lam+q.val)) else 0) ∈ basal b s := by
      split
      · exact Z.simple_block c lam q u
      exact Submodule.zero_mem _
    exact (not_ne_iff.mp fun e ↦ h ((in_basal _ _ _).mp h1 i e)).trans
      (not_ne_iff.mp fun e ↦ h ((in_basal _ _ _).mp h2 i e)).symm

include W H in
theorem killed (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u : R.weyl) :
    (Z.irreducible P c lam u).val q = 0 ↔
      ¬ Disjoint (R.descents lam u) (Q.wall lam q : Set _) := by
  rw [Z.lemma_3_15 P c lam q hd]
  split
  · next h => exact iff_of_false ((irrBasis I).ne_zero _) (not_not.mpr h)
  · next h => exact iff_of_true rfl h

end Standards
end BMSZ.Counting.Continuation.AV
