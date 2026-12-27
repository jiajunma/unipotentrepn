import CombUnipotent.Cartans.RealParameterSpPolar

/-! # The square-root equation equals the actual determinant after compact projection -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open RealMatrix Regular Standard FormData Lines Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)}
  (p : Standard.Position C H (Chart.realSympl t k A))
local notation "B" => Chart.realSympl t k A

def projected (z : Base t k A) : Base t k A :=
  signs t k 0 (component z) * exponential (circular (RealTorus.lift z))

omit [Fintype A] in
theorem projected_unitary (z : Base t k A) : Unitary (projected z) :=
  unitary_mul (signs_unitary _) (circular_unitary _)

omit [Fintype A] in
theorem polar (z : Base t k A) : projected z * exponential (radial (RealTorus.lift z)) = z := by
  rw [projected,mul_assoc,← RealTorus.exp_add,add_parts,RealTorus.decomposition]

theorem radial_trivial (v : Lie t k A) : factor t k A (exponential (radial v)) = 1 := by
  have he (i : Fin k) : (radial v).val (compactAxis i) = 0 := by
    change (2:ℝ)⁻¹ • (v.val (compactAxis i) - -conj (v.val (compactAxis i))) = 0
    rw [← show v.val (compactAxis i) = -conj (v.val (compactAxis i)) from v.property.2.1 _,
      sub_self,smul_zero]
  rw [factor_exp]
  simp [he]

theorem projected_factor (z : Base t k A) : factor t k A (projected z) = factor t k A z := by
  have he := congrArg (factor t k A) (polar z)
  rwa [map_mul,radial_trivial,mul_one] at he

theorem projected_compact (z : Base t k A) :
    (p.torus.symm (projected z)).val ∈ C.compactGroup := by
  rw [compact_iff p,MulEquiv.apply_symm_apply]
  exact projected_unitary _

theorem compact_determinant [FiniteDimensional ℂ V] (z : Base t k A) :
    LinearMap.det (Analysis.Symplectic.OrthogonalSum.positive C
      ⟨(p.torus.symm (projected z)).val,(projected_compact p z).1⟩) = factor t k A z := by
  rw [actual_factor p _ (projected_compact p z),MulEquiv.apply_symm_apply,projected_factor]

end BMSZ.Counting.CartanSp.Meta
