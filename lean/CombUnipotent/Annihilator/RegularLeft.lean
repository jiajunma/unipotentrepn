import CombUnipotent.Annihilator.Central
import CombUnipotent.Annihilator.Coefficients

/-!
# The commuting actions of Counting (3.6)

This construction applies to any two bases of functions with the same
pointwise formula on nested lattices. It keeps the whole ambient Weyl group
on the left and restricts only the coherent action.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall RealTorus.Coherent Module
open scoped Classical

section Group
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  (b : Basis H ℂ V)

/-- Left translation of the index of the Verma vector. -/
def left : Representation ℂ H V where
  toFun g := (b.equiv b (Equiv.mulLeft g)).toLinearMap
  map_one' := by
    apply b.ext
    intro k
    simp [Basis.equiv_apply]
  map_mul' g h := by
    apply b.ext
    intro k
    rw [mul_apply_eq_comp]
    simp [Basis.equiv_apply]

theorem left_apply (g h : H) : left b g (b h) = b (g*h) :=
  Basis.equiv_apply _ _ _ _

theorem commute_left (τ : Representation ℂ G V) (j : G →* H)
    (right : ∀ g k, τ g (b k) = b (k * (j g)⁻¹)) (u : H) (g : G) :
    Commute (left b u) (τ g) := by
  apply b.ext
  intro k
  rw [mul_apply_eq_comp,mul_apply_eq_comp,right,left_apply,left_apply,right,mul_assoc]

def integralVerma (J : Subgroup H) (τ : Representation ℂ J V)
    (hr : ∀ g k, τ g (b k) = b (k * g.val⁻¹)) : Verma (left b) τ where
  incl := J.subtype
  M g := b g.val
  first := b.coord 1
  delta g := by
    rw [Basis.coord_apply,Basis.repr_self_apply]
    simp
  left g h := left_apply _ _ _
  right g h := hr _ _

end Group

section Weights
variable {D : LieData} {B : Flag D} {R : B.Roots} {Q Q' : R.Lattice}
  {U : Type} [AddCommGroup U] [Module ℂ U]

/-- An actual family basis of the form Ψw(ν) = M(wν). -/
structure StandardBasis (P : RealTorus.Coherent.System Q.Q U) (lam : B.Weight)
    (M : B.Weight → U) where
  b : Basis R.weyl ℂ (Coh P)
  value (w : R.weyl) (q : Q.Q) : (b w).val q = M (w.val (lam + q.val))

namespace StandardBasis
variable {P : RealTorus.Coherent.System Q.Q U} {P' : RealTorus.Coherent.System Q'.Q U}
  {lam : B.Weight} {M : B.Weight → U} (b : StandardBasis (R := R) (Q := Q) P lam M)

def action := left b.b

theorem right (w : P.Invariant (Q.action lam)) (g : Q.stabilizer lam) (u : R.weyl) :
    RealTorus.Coherent.System.continuation w g (b.b u) = b.b (u * g.val⁻¹) := by
  apply Subtype.ext
  funext q
  rw [RealTorus.Coherent.System.continuation_apply,b.value,b.value,Q.shift]
  rfl

/-- Formula (3.6), with the inverse on the coherent side. -/
theorem eq_3_6 (w : P.Invariant (Q.action lam)) (v u : R.weyl) (g : Q.stabilizer lam) :
    b.action v (RealTorus.Coherent.System.continuation w g (b.b u)) =
      b.b (v * u * g.val⁻¹) := by
  rw [b.right,action,left_apply,mul_assoc]

theorem commute (w : P.Invariant (Q.action lam)) (g : Q.stabilizer lam) (v : R.weyl) :
    Commute (b.action v) (RealTorus.Coherent.System.continuation w g) :=
  commute_left _ _ (Q.stabilizer lam).subtype (b.right w) _ _

/-- The integral Verma vectors used by the matrix-coefficient construction. -/
def integral (w : P.Invariant (Q.action lam)) :
    Verma b.action ((RealTorus.Coherent.System.continuation w).comp (Q.integralIn lam)) :=
  integralVerma b.b _ _ fun g k ↦ b.right w (Q.integralIn lam g) k

variable (b' : StandardBasis (R := R) (Q := Q') P' lam M) (h : Q'.Q ≤ Q.Q)

theorem agrees (u : R.weyl) (q : Q'.Q) :
    (b.b u).val (0 + AddSubgroup.inclusion h q) = (b'.b ((Equiv.refl R.weyl) u)).val q := by
  rw [zero_add,b.value,b'.value]
  rfl

/-- Counting 3.4 for any two allowed nested lattices, using a common
base point in the smaller coset. -/
def restriction : Coh P ≃ₗ[ℂ] Coh P' :=
  equivalence (compatible_of_basis _ _ _ (b.agrees b' h)) _ _ _ (b.agrees b' h)

theorem apply_restriction (x : Coh P) (q : Q'.Q) :
    (b.restriction b' h x).val q = x.val (AddSubgroup.inclusion h q) := by
  change x.val (0 + AddSubgroup.inclusion h q) = _
  rw [zero_add]

theorem on_standard (u : R.weyl) : b.restriction b' h (b.b u) = b'.b u := by
  apply Subtype.ext
  funext q
  rw [apply_restriction,b.value,b'.value]
  rfl

theorem equivariant_left (v : R.weyl) (x : Coh P) :
    b.restriction b' h (b.action v x) = b'.action v (b.restriction b' h x) := by
  have eq : (b.restriction b' h).toLinearMap ∘ₗ b.action v =
      b'.action v ∘ₗ (b.restriction b' h).toLinearMap := by
    apply b.b.ext
    intro u
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,action,left_apply,on_standard]
  exact LinearMap.congr_fun eq x

theorem equivariant_right (w : P.Invariant (Q.action lam)) (w' : P'.Invariant (Q'.action lam))
    (g : Q.stabilizer lam) (g' : Q'.stabilizer lam) (e : g.val = g'.val) (x : Coh P) :
    b.restriction b' h (RealTorus.Coherent.System.continuation w g x) =
      RealTorus.Coherent.System.continuation w' g' (b.restriction b' h x) := by
  have eq : (b.restriction b' h).toLinearMap ∘ₗ RealTorus.Coherent.System.continuation w g =
      RealTorus.Coherent.System.continuation w' g' ∘ₗ (b.restriction b' h).toLinearMap := by
    apply b.b.ext
    intro u
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,right,on_standard,e]
  exact LinearMap.congr_fun eq x

end StandardBasis
end Weights
end BMSZ.Counting.Continuation.AV
