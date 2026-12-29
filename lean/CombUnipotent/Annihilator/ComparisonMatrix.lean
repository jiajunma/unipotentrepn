import CombUnipotent.Annihilator.Inverse

/-! # Counting (3.9) by comparison of the direct matrices -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Relation
open scoped Classical

theorem left_coord {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (b : Basis G ℂ V) (g : G) (x : V) (u : G) :
    b.coord (g*u) (left b g x) = b.coord u x := by
  suffices (b.coord (g*u)).comp (left b g) = b.coord u from DFunLike.congr_fun this x
  apply b.ext
  intro k
  rw [LinearMap.comp_apply,left_apply,Basis.coord_apply,Basis.coord_apply,
    Basis.repr_self_apply,Basis.repr_self_apply]
  simp

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]

omit H in
include N in
/-- Extend the block comparison by zero to columns outside the block. -/
theorem compare_row (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (d : R.weyl)
    (hp : R.PositiveRepresentative lam d) (u : R.integralGroup lam) (v : R.weyl) :
    Z.mult (lam+q.val) (d*u.val) (d*v) = Z.mult (lam+q.val) u.val v := by
  by_cases hv : v ∈ R.integralGroup lam
  · exact N.comparison _ hr hd d ((Flag.Roots.representative_eq Q lam q d).mpr hp)
      ⟨u.val,by rw [Flag.Roots.integral_eq]; exact u.prop⟩
      ⟨v,by rwa [Flag.Roots.integral_eq]⟩
  have h : u.val⁻¹*v ∉ R.integralGroup lam := fun e ↦
    hv (by simpa using (R.integralGroup lam).mul_mem u.prop e)
  have h' : (d*u.val)⁻¹*(d*v) ∉ R.integralGroup lam := by
    simpa [mul_inv_rev,mul_assoc] using h
  exact (of_not_not fun he ↦ h' (Z.direct_support lam q _ _ he)).trans
    (of_not_not fun he ↦ h (Z.direct_support lam q _ _ he)).symm

include N in
theorem compare_verma (d : R.weyl) (hp : R.PositiveRepresentative lam d)
    (u : R.integralGroup lam) :
    left (Z.irreducible P c lam) d ((Z.basis P c lam).b u.val) =
      (Z.basis P c lam).b (d*u.val) := by
  apply (Z.irreducible P c lam).ext_elem_iff.mpr
  intro v
  obtain ⟨w,rfl⟩ : ∃ w, d*w = v := ⟨d⁻¹*v,by simp⟩
  change (Z.irreducible P c lam).coord (d*w) _ = (Z.irreducible P c lam).coord (d*w) _
  refine (left_coord (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam) d
    ((Z.basis P c lam).b u.val) w).trans ?_
  rw [Z.direct,Z.direct,Z.compare_row lam _
    (Q.regular lam A.geometry).choose_spec.1 (Q.regular lam A.geometry).choose_spec.2 d hp u]

theorem principal (u : R.integralGroup lam) :
    Z.irreducible P c lam u.val ∈ basal (Z.basis P c lam).b
      (R.integralGroup lam : Set R.weyl) := by
  rw [in_basal]
  intro v hv
  by_contra hn
  have h : u.val⁻¹ * v ∉ R.integralGroup lam := fun e ↦
    hn (by simpa using (R.integralGroup lam).mul_mem u.prop e)
  apply hv
  change (Z.basis P c lam).b.coord v (Z.irreducible P c lam u.val) = 0
  rw [← Z.jantzen_cast,Z.lemma_3_5 P c lam _ _ h,Int.cast_zero]

include N in
/-- Inverting a single integral block also identifies the ambient left
action on its irreducible basis vectors. -/
theorem compare_simple (d : R.weyl) (hp : R.PositiveRepresentative lam d)
    (u : R.integralGroup lam) :
    (Z.basis P c lam).action d (Z.irreducible P c lam u.val) =
      Z.irreducible P c lam (d*u.val) := by
  let b := Z.basis P c lam
  let a := Z.irreducible P c lam
  have agree (x) (hx : x ∈ Submodule.span ℂ (b.b '' (R.integralGroup lam : Set R.weyl))) :
      b.action d x = left a d x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,hv,rfl⟩ := hx
      rw [StandardBasis.action,left_apply]
      exact (Z.compare_verma P c lam d hp ⟨v,hv⟩).symm
    | zero => rw [map_zero,map_zero]
    | add _ _ _ _ h k => rw [map_add,map_add,h,k]
    | smul _ _ _ h => rw [map_smul,map_smul,h]
  exact (agree _ (Z.principal P c lam u)).trans (left_apply _ _ _)

/-- The inverse matrix identity of Counting Lemma 3.6. -/
theorem lemma_3_6 (d : R.weyl) (hp : R.PositiveRepresentative lam d)
    (u v : R.integralGroup lam) :
    Z.jantzen P c lam (d*u.val) (d*v.val) = Z.jantzen P c lam u.val v.val := by
  apply Int.cast_injective (α := ℂ)
  rw [Z.jantzen_cast,Z.jantzen_cast,← Z.compare_simple P c lam d hp u,
    StandardBasis.action]
  exact left_coord (V := Coh (P.system c.χ lam)) _ _ _ _

include N in
theorem same_left (d : R.weyl) (hp : R.PositiveRepresentative lam d)
    (u : R.integralGroup lam) :
    d*u.val ∈ cell (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) u.val := by
  have h := Z.compare_simple P c lam d hp u
  refine ⟨ReflTransGen.single ⟨d,?_⟩,ReflTransGen.single ⟨d⁻¹,?_⟩⟩
  · rw [h]
    simp
  · rw [← h,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
    simp

include N in
/-- Each left cell meets the integral summand. This does not require
uniqueness of the positive representative. -/
theorem integral_cell [E : BMSZ.LocalAssumptions.RootImages R] (w : R.weyl) :
    ∃ u : R.integralGroup lam,
      w ∈ cell (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) u.val := by
  obtain ⟨d,hp,u,rfl⟩ := Q.representatives A.geometry E.images lam w
  exact ⟨u,Z.same_left P c lam d hp u⟩

/-- The right action in (3.11) uses the integral subgroup. -/
def rightAction (P : Products T Y.obj) (c : Central R) (lam : B.Weight) :
    Representation ℂ (R.integralGroup lam) (Coh (P.system c.χ lam)) :=
  (RealTorus.Coherent.System.continuation
    (P.invariant c lam A.centre.2 T.invariantCharacters)).comp (Q.integralIn lam)

/-- Counting 3.11 on the actual coherent family basis. -/
def leftCell (u : R.weyl) : Set R.weyl :=
  cell (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) u

def rightCell (u : R.weyl) : Set R.weyl :=
  cell (V := Coh (P.system c.χ lam)) (rightAction P c lam) (Z.irreducible P c lam) u

def doubleCell (u : R.weyl) : Set R.weyl :=
  double (W := Coh (P.system c.χ lam)) (Z.basis P c lam).action (rightAction P c lam)
    (Z.irreducible P c lam) u

def leftSpan (u : R.weyl) : Submodule ℂ (Coh (P.system c.χ lam)) :=
  basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam)
    {v | reach (V := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Z.irreducible P c lam) u v}

omit N in
theorem left_subset (u : R.weyl) : Z.leftCell P c lam u ⊆ Z.doubleCell P c lam u :=
  left_double

omit N in
theorem right_subset (u : R.weyl) : Z.rightCell P c lam u ⊆ Z.doubleCell P c lam u := by
  intro v hv
  exact ⟨ReflTransGen.mono (fun _ _ ↦ Or.inr) _ _ hv.1,
    ReflTransGen.mono (fun _ _ ↦ Or.inr) _ _ hv.2⟩
end Standards
end BMSZ.Counting.Continuation.AV
