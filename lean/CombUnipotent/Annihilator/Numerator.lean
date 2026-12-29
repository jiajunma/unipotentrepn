import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.Annihilator.ComparisonMatrix

/-!
# The polynomial numerator on a coherent family

The linear operator attached to a family is its Verma expansion acting
on polynomial functions. The first variable uses the ambient Weyl group
and the second variable uses the integral group with the inverse on the right.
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

/-- Evaluate the group algebra element attached to the Verma coefficients. -/
def matrix : Coh (P.system c.χ lam) →ₗ[ℂ] Module.End ℂ (B.h → ℂ) :=
  (Z.basis P c lam).b.constr ℂ R.onCartan

omit N in
theorem matrix_verma (u : R.weyl) :
    Z.matrix P c lam ((Z.basis P c lam).b u) = R.onCartan u := by
  rw [matrix,Basis.constr_basis]

omit N in
theorem matrix_left (u : R.weyl) (z : Coh (P.system c.χ lam)) :
    Z.matrix P c lam ((Z.basis P c lam).action u z) =
      R.onCartan u * Z.matrix P c lam z := by
  have e : (Z.matrix P c lam).comp ((Z.basis P c lam).action u) =
      (LinearMap.mulLeft ℂ (R.onCartan u)).comp (Z.matrix P c lam) := by
    apply (Z.basis P c lam).b.ext
    intro v
    rw [LinearMap.comp_apply,StandardBasis.action,left_apply,matrix_verma,
      LinearMap.comp_apply,matrix_verma,map_mul]
    rfl
  exact LinearMap.congr_fun e z

omit N in
theorem matrix_right (g : R.integralGroup lam) (z : Coh (P.system c.χ lam)) :
    Z.matrix P c lam (rightAction P c lam g z) =
      Z.matrix P c lam z * R.onCartan g.val⁻¹ := by
  have e : (Z.matrix P c lam).comp (rightAction P c lam g) =
      (LinearMap.mulRight ℂ (R.onCartan g.val⁻¹)).comp (Z.matrix P c lam) := by
    apply (Z.basis P c lam).b.ext
    intro v
    have he : (rightAction P c lam g) ((Z.basis P c lam).b v) =
        (Z.basis P c lam).b (v * g.val⁻¹) :=
      (Z.basis P c lam).right (P.invariant c lam A.centre.2 T.invariantCharacters)
        (Q.integralIn lam g) v
    rw [LinearMap.comp_apply,he,matrix_verma,LinearMap.comp_apply,matrix_verma,map_mul]
    rfl
  exact LinearMap.congr_fun e z

/-- The degree d expression in (3.10) before taking the first nonzero degree. -/
def numerator (u : R.weyl) (d : ℕ) (ν : B.Weight) : B.h → ℂ :=
  Z.matrix P c lam (Z.irreducible P c lam u) ((⇑ν : B.h → ℂ)^d)

omit N in
theorem matrix_power (z : Coh (P.system c.χ lam)) (d : ℕ) (ν : B.Weight) :
    Z.matrix P c lam z ((⇑ν : B.h → ℂ)^d) ∈ Powers.space ⊤ d := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  rw [← (Z.basis P c lam).b.sum_repr z,map_sum,LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply,matrix_verma,R.on_power]
  exact Submodule.smul_mem _ _ (Powers.pure Submodule.mem_top _)

theorem eq_3_10 [Fintype R.weyl] (u : R.weyl) (d : ℕ) (x : B.h) (ν : B.Weight) :
    Z.numerator P c lam u d ν x =
      ∑ v, (Z.jantzen P c lam u v : ℂ) * (v.val ν x)^d := by
  rw [numerator,Z.expansion P c lam u,map_sum,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply,matrix_verma,R.on_power]
  rfl

/-- Minimality is over polynomial functions on both variables. -/
def FirstDegree (u : R.weyl) (d : ℕ) : Prop :=
  (∀ e < d, ∀ ν, Z.numerator P c lam u e ν = 0) ∧ ∃ ν, Z.numerator P c lam u d ν ≠ 0

end Standards
end BMSZ.Counting.Continuation.AV
