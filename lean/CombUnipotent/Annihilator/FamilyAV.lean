import CombUnipotent.Annihilator.CutCategory
import CombUnipotent.Annihilator.SimpleFamily

/-!
# The annihilator variety detected by one regular value

The support of a virtual class uses its nonzero simple coefficients.
For a genuine class it is the PBW variety of the annihilator of the object.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I} {M : I → Fibre D.U}

/-- Support of a complex combination of simple classes. -/
def classAV (M : I → Fibre D.U) (z : KGroup I) : Set (Dual ℂ D.L) :=
  {ξ | ∃ i, (irrBasis I).repr z i ≠ 0 ∧ ξ ∈ D.pbw.av (M i)}

theorem classAV_subset (z : KGroup I) (S : Set (Dual ℂ D.L)) :
    classAV M z ⊆ S ↔ z ∈ basal (irrBasis I) {i | D.pbw.av (M i) ⊆ S} := by
  rw [in_basal]
  exact ⟨fun h i hi _ hξ ↦ h ⟨i,hi,hξ⟩,fun h _ ⟨i,hi,hξ⟩ ↦ h i hi hξ⟩

theorem classAV_irr (M : I → Fibre D.U) (i : I) :
    classAV M (irrBasis I i) = D.pbw.av (M i) := by
  ext ξ
  simp [classAV,Finsupp.single_apply]

theorem classAV_genuine {X : Fibre D.U} {l : List I} (s : Series X M ⊤ l) :
    classAV M (classOf l) = D.pbw.av X := by
  apply le_antisymm
  · exact (classAV_subset _ _).mpr ((D.pbw.class_iff s _).mpr le_rfl)
  · exact (D.pbw.class_iff s _).mp ((classAV_subset _ _).mp le_rfl)

namespace Products
variable (P : Products T M) (c : Central R) (lam : B.Weight)
    (x : Coh (P.system c.χ lam))

/-- Union of the supports of all values. -/
def familyAV : Set (Dual ℂ D.L) := ⋃ q, classAV M (x.val q)

variable [A : BMSZ.LocalAssumptions.RootAndCentre R]
    [C : BMSZ.LocalAssumptions.FiniteCharacters T]

/-- No positivity assumption on x and no condition on the other points. -/
theorem cutoff_iff (live : ∀ i, Nontrivial (M i).V) (q : Q.Q)
    (hr : R.RegularWeight (lam+q.val)) (S : Set (Dual ℂ D.L)) :
    P.familyAV c lam x ⊆ S ↔ classAV M (x.val q) ⊆ S := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  let w := P.invariant c lam A.centre.2 T.invariantCharacters
  let Y := P.coefficients c lam w
  let U := P.shifts c lam w R.root_geometry A.centre.2 C.orbits live
  have hd := P.diagonal c lam w R.root_geometry A.centre.2 C.orbits live
  rw [familyAV,Set.iUnion_subset_iff]
  simp_rw [classAV_subset]
  exact (mem_families (P := chart w) (Y.space S) x).symm.trans
    (U.all_iff (Y.space S) (Y.tensor_stable S) (Y.projection_stable S U hd)
      (Q.free lam R.root_geometry hr) x)

theorem regular_AV (live : ∀ i, Nontrivial (M i).V)
    (q : Q.Q) (hr : R.RegularWeight (lam+q.val)) :
    P.familyAV c lam x = classAV M (x.val q) :=
  Set.Subset.antisymm ((P.cutoff_iff c lam x live q hr _).mpr le_rfl)
    (Set.subset_iUnion (fun p ↦ classAV M (x.val p)) q)

theorem two_regular (live : ∀ i, Nontrivial (M i).V)
    (p q : Q.Q) (hp : R.RegularWeight (lam+p.val)) (hq : R.RegularWeight (lam+q.val)) :
    classAV M (x.val p) = classAV M (x.val q) :=
  (P.regular_AV c lam x live p hp).symm.trans (P.regular_AV c lam x live q hq)

end Products

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]

/-- The whole support of a highest weight family is one annihilator variety. -/
theorem family_AV (u : R.weyl) (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) :
    P.familyAV c lam (Z.irreducible P c lam u) =
      D.pbw.av (Y.obj (Z.label (u.val (lam+q.val)))) := by
  rw [P.regular_AV c lam _ (fun i ↦ (Y.simple i).1) q hr,
    Z.eq_3_5 P c lam u q hr hd,simple,classAV_irr]

/-- The geometric part of 3.28 before identification with a Springer orbit. -/
theorem cutoff (u : R.weyl) (S : Set (Dual ℂ D.L))
    (q : Q.Q) (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val)) :
    Z.irreducible P c lam u ∈ Y.CohS S P c lam ↔
      D.pbw.av (Y.obj (Z.label (u.val (lam+q.val)))) ⊆ S := by
  rw [← Z.family_AV P c lam u q hr hd,Products.familyAV,Set.iUnion_subset_iff,Y.mem_CohS]
  simp_rw [classAV_subset,Y.KS_eq]

/-- The entire cutoff is the span of the simple families passing that test. -/
theorem cutoff_span (S : Set (Dual ℂ D.L)) (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) :
    Y.CohS S P c lam = basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam)
      {u | D.pbw.av (Y.obj (Z.label (u.val (lam+q.val)))) ⊆ S} := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  let w := P.invariant c lam A.centre.2 T.invariantCharacters
  let U := P.coefficients c lam w
  let X := fun u : R.weyl ↦ Y.obj (Z.label (u.val (lam+q.val)))
  let E : U.Regular (Z.irreducible P c lam) q X :=
    { regular := Q.free lam R.root_geometry hr
      label := Z.orbit c R.root_geometry (H.classification c) _ hr
      hit := fun u ↦ Z.eq_3_5 P c lam u q hr hd
      agrees := fun _ ↦ rfl }
  have he : Y.CohS S P c lam = U.cutoff S := by
    ext x
    rw [Y.mem_CohS,Coefficients.cutoff,mem_families,Y.KS_eq]
    rfl
  exact he.trans (E.criterion S _ (P.diagonal c lam w R.root_geometry A.centre.2 C.orbits
    (fun i ↦ (Y.simple i).1)))


end Standards
end BMSZ.Counting.Continuation.AV
