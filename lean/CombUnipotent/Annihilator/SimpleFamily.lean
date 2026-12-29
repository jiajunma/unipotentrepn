import CombUnipotent.Annihilator.Multiplicities

/-! # The simultaneous irreducible basis at regular dominant weights -/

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

/-- Take the coefficient of L(vν) after evaluation, at any parameter. -/
def read (q : Q.Q) (v : R.weyl) : Coh (P.system c.χ lam) →ₗ[ℂ] ℂ :=
  ((irrBasis I).coord (Z.label (v.val (lam+q.val)))).comp
    ((chart (P.invariant c lam A.centre.2 T.invariantCharacters)).value q)

theorem read_verma (q : Q.Q) (u v : R.weyl) :
    Z.read P c lam q v ((Z.basis P c lam).b u) = (Z.mult (lam+q.val) u v : ℂ) := by
  change (irrBasis I).repr (((Z.basis P c lam).b u).val q) _ = _
  rw [StandardBasis.value,verma,classOf,counted]
  rfl

/-- Construct a basis at a single regular point. -/
def atRegular (p : Q.Q) (hr : R.RegularWeight (lam+p.val)) :
    {b : Basis R.weyl ℂ (Coh (P.system c.χ lam)) //
      ∀ u, (b u).val p = Z.simple (u.val (lam+p.val))} := by
  let ev : Coh (P.system c.χ lam) →ₗ[ℂ] KGroup I :=
    (chart (P.invariant c lam A.centre.2 T.invariantCharacters)).value p
  have hb := Z.regular_evaluation P c lam A.centre.2 T.invariantCharacters (H.tensor P)
    R.root_geometry (H.classification c) H.triangular C.orbits p hr
  have hi : Function.Injective ev := Chart.injective _ hb.1
  let j := Z.orbit c R.root_geometry (H.classification c) _ hr
  have he : LinearMap.range ev = basal (irrBasis I) (Set.range j) := by
    unfold j
    rw [← Z.block c A.centre.2 R.root_geometry (H.classification c) _ hr]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.prop.1 p
    intro z hz
    obtain ⟨y,hy⟩ := hb.2 ⟨z,hz⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  refine ⟨basisIn (V := Coh (P.system c.χ lam)) (U := KGroup I) (irrBasis I) j
    (f := ev) (hinj := hi) (he := he),fun u ↦ ?_⟩
  exact basisIn_apply (V := Coh (P.system c.χ lam)) (U := KGroup I) (irrBasis I) j
    (f := ev) (hinj := hi) (he := he) u

/-- The coordinate in the lifted basis is the corresponding composition
number after regular evaluation. -/
theorem atRegular_coord (p : Q.Q) (hr : R.RegularWeight (lam+p.val)) (v : R.weyl) :
    (Z.atRegular P c lam p hr).val.coord v = Z.read P c lam p v := by
  apply (Z.atRegular P c lam p hr).val.ext
  intro u
  change ((Z.atRegular P c lam p hr).val.repr _ v) = (irrBasis I).repr
    (((Z.atRegular P c lam p hr).val u).val p) (Z.label (v.val (lam+p.val)))
  rw [(Z.atRegular P c lam p hr).prop,simple,Basis.repr_self_apply,Basis.repr_self_apply]
  have e : Z.label (u.val (lam+p.val)) = Z.label (v.val (lam+p.val)) ↔ u = v :=
    (Z.orbit c R.root_geometry (H.classification c) _ hr).injective.eq_iff
  simp only [e]

include H in
theorem read_equal (p q : Q.Q) (v : R.weyl)
    (h : ∀ u, Z.mult (lam+p.val) u v = Z.mult (lam+q.val) u v) :
    Z.read P c lam p v = Z.read P c lam q v := by
  apply (Z.basis P c lam).b.ext
  intro u
  rw [Z.read_verma,Z.read_verma,h]

variable [N : BMSZ.LocalAssumptions.VermaNumbers Z]

/-- The direct matrix determines all regular dominant lifts simultaneously. -/
theorem same (p q : Q.Q) (hr : R.RegularWeight (lam+p.val))
    (hd : R.DominantWeight (lam+p.val)) (hr' : R.RegularWeight (lam+q.val))
    (hd' : R.DominantWeight (lam+q.val)) :
    (Z.atRegular P c lam p hr).val = (Z.atRegular P c lam q hr').val := by
  have hq : (lam+q.val)-(lam+p.val) ∈ R.weightGroup :=
    Q.integral (by rw [add_sub_add_left_eq_sub]; exact Q.Q.sub_mem q.prop p.prop)
  apply DFunLike.ext
  intro u
  apply (Z.atRegular P c lam q hr').val.ext_elem_iff.mpr
  intro v
  change (Z.atRegular P c lam q hr').val.coord v _ =
    (Z.atRegular P c lam q hr').val.coord v _
  have he := Z.read_equal P c lam p q v
    (fun a ↦ N.translation _ _ hq hr hd hr' hd' a v)
  rw [Z.atRegular_coord]
  conv_lhs => rw [← he,← Z.atRegular_coord P c lam p hr,Basis.coord_apply,Basis.repr_self_apply]
  rw [← Z.atRegular_coord P c lam q hr',Basis.coord_apply,Basis.repr_self_apply]

/-- The simultaneous basis of (3.5). -/
def irreducible : Basis R.weyl ℂ (Coh (P.system c.χ lam)) :=
  (Z.atRegular P c lam (Q.regular lam R.root_geometry).choose
    (Q.regular lam R.root_geometry).choose_spec.1).val

include N in
theorem eq_3_5 (u : R.weyl) (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) :
    (Z.irreducible P c lam u).val q = Z.simple (u.val (lam+q.val)) := by
  unfold irreducible
  rw [Z.same P c lam _ q _ (Q.regular lam R.root_geometry).choose_spec.2 hr hd]
  exact (Z.atRegular P c lam q hr).prop u

include N in
theorem unique_3_5 (u : R.weyl) (x : Coh (P.system c.χ lam))
    (hx : ∀ q : Q.Q, R.RegularWeight (lam+q.val) → R.DominantWeight (lam+q.val) →
      x.val q = Z.simple (u.val (lam+q.val))) :
    x = Z.irreducible P c lam u := by
  obtain ⟨q,hr,hd⟩ := Q.regular lam R.root_geometry
  apply P.injective c lam R.root_geometry A.centre.2 T.invariantCharacters C.orbits
    (fun i ↦ (Y.simple i).1) q hr
  exact Subtype.ext ((hx q hr hd).trans (Z.eq_3_5 P c lam u q hr hd).symm)

omit N in
/-- Direct composition coefficients at the chosen anchor. -/
theorem direct (u v : R.weyl) :
    (Z.irreducible P c lam).coord v ((Z.basis P c lam).b u) =
      (Z.mult (lam+(Q.regular lam R.root_geometry).choose.val) u v : ℂ) := by
  rw [irreducible,Z.atRegular_coord,Z.read_verma]


end Standards
end BMSZ.Counting.Continuation.AV
