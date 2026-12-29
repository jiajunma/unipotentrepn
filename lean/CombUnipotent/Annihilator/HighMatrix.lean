import CombUnipotent.Annihilator.IntegralTest

/-!
# Matrix values in the integral summand

Annihilator inclusion transfers vanishing at the input. Injective
regular evaluation turns this into vanishing of the family.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]
  [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
  [Top : BMSZ.LocalAssumptions.VermaTop Z]
  [Fintype (R.integralGroup lam)]
  {q p : Q.Q} {s : Finset Q.Q} {E : s → MatrixLift D.U}

include W H N C Top in
theorem integral_value {J : Type} {M : J → Fibre D.U} (U : Products T M)
    (hs : Points lam q s) (hd : R.DominantWeight (lam+q.val))
    (hr : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (sep : (Q.weights lam).Separates q p) (split : Z.Splits P c lam q p s E U)
    (live : ∀ j, Nontrivial (M j).V) (j : J)
    (hj : Generalized (c.χ (lam+q.val)) (M j)) (x : Coh (U.system c.χ lam))
    (hx : x.val q = irrBasis J j) (v : R.integralGroup lam)
    (hv : Disjoint (R.descents lam v.val) (Q.wall lam q : Set _)) :
    Nonempty ((E (hs.index (Q.integralIn lam v))).Value (M j) M (irrBasis J)
      ((Z.integralTest P c lam U v.val x).val p)) := by
  have := R.root_geometry.finite
  let : Fintype (Q.stabilizer lam) := Fintype.ofFinite _
  rw [Z.integral_test P c lam U hs hd _ hv]
  exact Z.projective_value P c lam hs U hr hdp sep split live j hj x hx _

omit W N Top in
include H A in
theorem generalized_orbit (ν : B.Weight) (u : R.weyl) :
    Generalized (c.χ ν) (Y.obj (Z.label (u.val ν))) := by
  rw [(A.centre.2 c ν (u.val ν)).mpr ⟨u,rfl⟩]
  exact (H.classification c).2 _

include W H N C Top in
/-- The image on a highest weight simple is the regular evaluation of
the corresponding integral test. -/
theorem high_value (hs : Points lam q s) (hd : R.DominantWeight (lam+q.val))
    (hr : R.RegularWeight (lam+p.val)) (hdp : R.DominantWeight (lam+p.val))
    (sep : (Q.weights lam).Separates q p) (split : Z.Splits P c lam q p s E P)
    (u : R.weyl) (hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _))
    (v : R.integralGroup lam) (hv : Disjoint (R.descents lam v.val) (Q.wall lam q : Set _)) :
    Nonempty ((E (hs.index (Q.integralIn lam v))).Value
      (Y.obj (Z.label (u.val (lam+q.val)))) Y.obj (irrBasis I)
      ((Z.integralTest P c lam P v.val (Z.irreducible P c lam u)).val p)) := by
  refine Z.integral_value P c lam P hs hd hr hdp sep split (fun i ↦ (Y.simple i).1)
    _ (Z.generalized_orbit c _ u) _ ?_ v hv
  rw [Z.lemma_3_15 P c lam q hd,ite_eq_left hu]
  rfl

omit W Top in
include N in
theorem detect_at (hr : R.RegularWeight (lam+p.val)) (v : R.integralGroup lam) :
    (Z.integralTest P c lam P v.val (Z.irreducible P c lam v.val)).val p ≠ 0 := by
  intro he
  apply (Z.integralBlock P c lam).detects (Z.irreducible P c lam) (Z.integral_member P c lam v)
  apply P.injective c lam R.root_geometry A.centre.2 T.invariantCharacters C.orbits
    (fun i ↦ (Y.simple i).1) p hr
  exact Subtype.ext he

omit W Top in
include N in
theorem vanish_integral (u : R.integralGroup lam) (v : R.weyl)
    (hn : ¬ reach (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
      (Z.irreducible P c lam) u.val v) :
    Z.integralTest P c lam P v (Z.irreducible P c lam u.val) = 0 :=
  (Z.integralBlock P c lam).vanish (Z.irreducible P c lam) (Z.integral_member P c lam u) hn

include W H N C Top in
/-- An inclusion of ideals forces the second integral label to be
in the left span of the first. No real group hypothesis is used. -/
theorem integral_converse [BG : BMSZ.LocalAssumptions.ProjectiveHigh Z P c]
    (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u v : R.integralGroup lam)
    (hu : Disjoint (R.descents lam u.val) (Q.wall lam q : Set _))
    (hv : Disjoint (R.descents lam v.val) (Q.wall lam q : Set _))
    (hl : Z.ideal (lam+q.val) u.val ≤ Z.ideal (lam+q.val) v.val) :
    reach (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action
      (Z.irreducible P c lam) u.val v.val := by
  have := R.root_geometry.finite
  obtain ⟨p,hr,hp,hsep⟩ := Q.auxiliary lam R.root_geometry q
  obtain ⟨s,hs⟩ := Points.exists_points Q lam q
  obtain ⟨E,he⟩ := BG.decomposition lam q p s hs hd hr hp
  obtain ⟨a⟩ := Z.high_value P c lam hs hd hr hp hsep he u.val hu v hv
  obtain ⟨b⟩ := Z.high_value P c lam hs hd hr hp hsep he v.val hv v hv
  by_contra hn
  apply Z.detect_at P c lam hr v
  apply b.zero_iff.mpr
  apply (E _).monotone hl
  apply a.zero_iff.mp
  rw [Z.vanish_integral P c lam u _ hn]
  rfl


end Standards
end BMSZ.Counting.Continuation.AV
