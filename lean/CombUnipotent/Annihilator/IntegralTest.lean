import CombUnipotent.Annihilator.ProjectiveValue
import CombUnipotent.Annihilator.WallOrder

/-!
# From the full stabilizer sum to an integral coefficient

The integral Verma block detects itself. Columns outside that block
are identically zero for integral tests. A surviving integral label
selects exactly the terms of the full test in the integral subgroup.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

theorem integral_span {G L : Type} [Group G] [AddCommGroup L] [Module ℂ L]
    (b : Basis G ℂ L) (K : Subgroup G) [Fintype K] (τ : Representation ℂ K L)
    (hr : ∀ g k, τ g (b k) = b (k * g.val⁻¹)) (x : L)
    (hx : x ∈ basal b (K : Set G)) : (integralVerma b K τ hr).inBlock x := by
  let j := fun g : K ↦ g.val
  have e : Set.range j = (K : Set G) :=
    Set.ext fun g ↦ ⟨by rintro ⟨w,rfl⟩; exact w.prop,fun hg ↦ ⟨⟨g,hg⟩,rfl⟩⟩
  rw [← e] at hx
  exact ⟨fun v ↦ b.coord (j v) x,sum_over_labels b j Subtype.val_injective x hx⟩

/-- The integral action on either class space. -/
def Products.integralAction {J : Type} {M : J → Fibre D.U}
    (U : Products T M) (c : Central R) (lam : B.Weight)
    [A : BMSZ.LocalAssumptions.RootAndCentre R] :
    Representation ℂ (R.integralGroup lam) (Coh (U.system c.χ lam)) :=
  (RealTorus.Coherent.System.continuation
    (U.invariant c lam A.centre.2 T.invariantCharacters)).comp (Q.integralIn lam)

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]

/-- The integral Verma vectors inside the actual coherent module. -/
def integralBlock :
    Verma (W := Coh (P.system c.χ lam)) (G := R.integralGroup lam) (H := R.weyl)
      (Z.basis P c lam).action (rightAction P c lam) :=
  (Z.basis P c lam).integral (P.invariant c lam A.centre.2 T.invariantCharacters)

variable [Fintype (R.integralGroup lam)]

include N in
theorem integral_member (u : R.integralGroup lam) :
    (Z.integralBlock P c lam).inBlock (Z.irreducible P c lam u.val) := by
  unfold integralBlock StandardBasis.integral
  refine integral_span (L := Coh (P.system c.χ lam)) (G := R.weyl) _ _ _ _ _ ?_
  exact Z.principal P c lam u

variable {J : Type} {M : J → Fibre D.U} (U : Products T M)

/-- The operator on an arbitrary coherent category indexed by a Weyl label. -/
def integralTest (y : R.weyl) : Module.End ℂ (Coh (U.system c.χ lam)) :=
  (Z.integralBlock P c lam).test (V := Coh (U.system c.χ lam))
    (U.integralAction c lam) (Z.irreducible P c lam) y

include N in
theorem off_block (y : R.weyl) (hy : y ∉ R.integralGroup lam) :
    Z.integralTest P c lam U y = 0 := by
  apply LinearMap.ext
  intro x
  rw [integralTest,Verma.test_apply,LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro g _
  change (Z.irreducible P c lam).coord y ((Z.basis P c lam).b g.val) • _ = _
  have hz : Z.mult (lam+(Q.regular lam R.root_geometry).choose.val) g.val y = 0 := by
    by_contra h
    have ht := (R.integralGroup lam).mul_mem g.prop (Z.direct_support lam _ _ _ h)
    exact hy (by simpa using ht)
  rw [Z.direct,hz,Nat.cast_zero,zero_smul]

variable [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
    [Fintype (Q.stabilizer lam)] {q : Q.Q} {s : Finset Q.Q} (hs : Points lam q s)

omit N [Fintype (R.integralGroup lam)] [Fintype (Q.stabilizer lam)] in
include W H in
theorem test_column (hd : R.DominantWeight (lam+q.val)) (v : R.integralGroup lam)
    (hv : Disjoint (R.descents lam v.val) (Q.wall lam q : Set _)) (g : Q.stabilizer lam) :
    ((Z.factors (lam+((Q.action lam).act g q).val)).count
      (Z.pointLabel lam (hs.index (Q.integralIn lam v))) : ℂ) =
      (Z.irreducible P c lam).coord v.val ((Z.basis P c lam).b g.val) := by
  rw [← Z.atWall_coord P c lam q hd _ hv,Z.read_verma]
  unfold pointLabel Points.index
  simp only [Q.shift]
  rfl

include W N H in
theorem integral_test (hd : R.DominantWeight (lam+q.val)) (v : R.integralGroup lam)
    (hv : Disjoint (R.descents lam v.val) (Q.wall lam q : Set _))
    (x : Coh (U.system c.χ lam)) :
    Z.integralTest P c lam U v.val x =
      Z.testAt c lam (q := q) U (hs.index (Q.integralIn lam v)) x := by
  rw [integralTest,Verma.test_apply,testAt]
  apply Fintype.sum_of_injective (Q.integralIn lam)
    (Subgroup.inclusion_injective (Q.integral_le lam))
  · intro g hg
    have hz : Z.mult (lam+q.val) g.val v.val = 0 := by
      by_contra h
      have h₀ := Z.direct_support lam q _ _ h
      have hg' : g.val ∈ R.integralGroup lam := by
        simpa [mul_inv_rev,mul_assoc] using
          (R.integralGroup lam).mul_mem v.prop ((R.integralGroup lam).inv_mem h₀)
      exact hg ⟨⟨g.val,hg'⟩,rfl⟩
    rw [Z.test_column P c lam hs hd _ hv,← Z.atWall_coord P c lam q hd _ hv,
      Z.read_verma,hz,Nat.cast_zero,zero_smul]
  · intro g
    rw [Z.test_column P c lam hs hd _ hv]
    rfl


end Standards
end BMSZ.Counting.Continuation.AV
