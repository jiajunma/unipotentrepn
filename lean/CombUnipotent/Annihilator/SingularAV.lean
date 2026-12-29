import CombUnipotent.Annihilator.SingularEvaluation
import CombUnipotent.Annihilator.FamilyAV
import CombUnipotent.Annihilator.Average

/-! # Annihilator varieties at surviving singular specializations -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- A lift all of whose values are supported on the variety of the
specified evaluation. The initial vector need not be a basis vector. -/
theorem HighestLabels.lift_AV (Y : HighestLabels B I) (P : Products T Y.obj)
    (c : Central R) (lam : B.Weight) [A : BMSZ.LocalAssumptions.RootAndCentre R]
    [C : BMSZ.LocalAssumptions.FiniteCharacters T] (q : Q.Q)
    (z : Coh (P.system c.χ lam)) (S : Set (Dual ℂ D.L)) (h : classAV Y.obj (z.val q) ⊆ S) :
    ∃ x ∈ Y.CohS S P c lam, x.val q = z.val q := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  let : Fintype (Q.stabilizer lam) := Fintype.ofFinite _
  obtain ⟨p,hr,_⟩ := Q.regular lam R.root_geometry
  let w := P.invariant c lam A.centre.2 T.invariantCharacters
  let U := P.shifts c lam w R.root_geometry A.centre.2 C.orbits (fun j ↦ (Y.simple j).1)
  let M := P.coefficients c lam w
  have dt := P.diagonal c lam w R.root_geometry A.centre.2 C.orbits (fun j ↦ (Y.simple j).1)
  have hx : (chart w).value q z ∈ M.space S := (classAV_subset _ _).mp h
  obtain ⟨x,he,hxS⟩ := U.average (M.space S) (M.tensor_stable S)
    (M.projection_stable S U dt) (Q.free lam R.root_geometry hr) q z hx
  refine ⟨x,?_,he⟩
  rw [Y.mem_CohS,Y.KS_eq]
  exact (mem_families (P := chart w) (M.space S) x).mp hxS

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [W : BMSZ.LocalAssumptions.WallNumbers Z Q]

/-- If the simple coordinate survives, it is read at the singular
point without contributions from any other regular label. -/
theorem live_coord (q : Q.Q) (hd : R.DominantWeight (lam+q.val))
    (u : R.weyl) (hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _))
    (x : Coh (P.system c.χ lam)) (hx : x.val q = Z.simple (u.val (lam+q.val))) :
    (Z.irreducible P c lam).repr x u = 1 := by
  change (Z.irreducible P c lam).coord u x = _
  rw [← Z.atWall_coord P c lam q hd u hu]
  change (irrBasis I).repr (x.val q) _ = _
  rw [hx,simple]
  simp

variable [N : BMSZ.LocalAssumptions.VermaNumbers Z]

include N in
omit W in
theorem support_coord (p : Q.Q) (hr : R.RegularWeight (lam+p.val))
    (hp : R.DominantWeight (lam+p.val)) (S : Set (Dual ℂ D.L))
    (x : Coh (P.system c.χ lam)) (hc : x ∈ Y.CohS S P c lam) (u : R.weyl)
    (hn : (Z.irreducible P c lam).repr x u ≠ 0) :
    D.pbw.av (Y.obj (Z.label (u.val (lam+p.val)))) ⊆ S := by
  rw [Z.cutoff_span P c lam S p hr hp,in_basal] at hc
  exact hc u hn

include W N in
/-- Equality at the wall by lifting into the cutoff defined by the
singular simple itself. There is no translation out of the wall here. -/
theorem singular_AV (q : Q.Q) (hd : R.DominantWeight (lam+q.val))
    (u : R.weyl) (hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _)) :
    P.familyAV c lam (Z.irreducible P c lam u) =
      D.pbw.av (Y.obj (Z.label (u.val (lam+q.val)))) := by
  have he : (Z.irreducible P c lam u).val q = Z.simple (u.val (lam+q.val)) := by
    rw [Z.lemma_3_15 P c lam q hd u,ite_eq_left hu]
  have ha : classAV Y.obj ((Z.irreducible P c lam u).val q) =
      D.pbw.av (Y.obj (Z.label (u.val (lam+q.val)))) := by
    rw [he,simple,classAV_irr]
  refine Set.Subset.antisymm ?_ ?_
  · obtain ⟨x,hc,hx⟩ := Y.lift_AV P c lam q (Z.irreducible P c lam u) _ ha.subset
    obtain ⟨p,hr,hp⟩ := Q.regular lam R.root_geometry
    rw [Z.family_AV P c lam u p hr hp]
    apply Z.support_coord P c lam p hr hp _ x hc u
    rw [Z.live_coord P c lam q hd u hu x (hx.trans he)]
    exact one_ne_zero
  · rw [← ha]
    exact Set.subset_iUnion (fun t ↦ classAV Y.obj ((Z.irreducible P c lam u).val t)) q

include W N in
theorem survives_AV (p q : Q.Q) (hr : R.RegularWeight (lam+p.val))
    (hp : R.DominantWeight (lam+p.val)) (hd : R.DominantWeight (lam+q.val))
    (u : R.weyl) (h : (Z.irreducible P c lam u).val q ≠ 0) :
    D.pbw.av (Y.obj (Z.label (u.val (lam+p.val)))) =
      D.pbw.av (Y.obj (Z.label (u.val (lam+q.val)))) := by
  have hu := of_not_not fun hn ↦ h ((Z.killed P c lam q hd u).mpr hn)
  exact (Z.family_AV P c lam u p hr hp).symm.trans (Z.singular_AV P c lam q hd u hu)


end Standards
end BMSZ.Counting.Continuation.AV
