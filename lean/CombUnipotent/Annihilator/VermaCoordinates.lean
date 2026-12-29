import CombUnipotent.Annihilator.VermaMonomials
import CombUnipotent.Annihilator.CharacterPolynomial

/-! # All negative PBW coordinates on the presented Verma module
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- The basis used at every specialization. The index set does not
depend on the infinitesimal character. -/
def presentedBasis (ν : B.Weight) :
    Basis (Multiset R.positive) ℂ (R.presented ν).V :=
  Basis.mk (R.lower_independent (R.presented_kernel ν))
    (R.lower_span (M := R.presented ν) (v := R.vector ν) (ν := ν)
      ⟨(R.presented_kernel ν).ge, R.presented_cyclic ν⟩)

theorem presented_basis_apply (ν : B.Weight) (s : Multiset R.positive) :
    R.presentedBasis ν s = (R.presented ν).d (word R.lower s.toList) (R.vector ν) :=
  Basis.mk_apply _ _ _

def coefficients (ν : B.Weight) :
    D.U →ₗ[ℂ] (Multiset R.positive →₀ ℂ) :=
  (R.presentedBasis ν).repr.toLinearMap.comp (PBW.onVector (R.presented ν) (R.vector ν))

theorem coefficients_lower (ν : B.Weight) (s : Multiset R.positive) :
    R.coefficients ν (word R.lower s.toList) = Finsupp.single s 1 := by
  change (R.presentedBasis ν).repr
    ((R.presented ν).d (word R.lower s.toList) (R.vector ν)) = _
  rw [← R.presented_basis_apply, Basis.repr_self]

theorem coefficients_borel (ν : B.Weight) (u : D.U) (x : B.b) :
    R.coefficients ν (u * D.gen x.val) =
      (ν - R.rho) (B.pr x) • R.coefficients ν u := by
  have hm : u * (D.gen x.val - algebraMap ℂ D.U ((ν-R.rho) (B.pr x))) ∈ R.relations ν :=
    (R.relations ν).smul_mem u (Submodule.subset_span (Set.mem_range_self x))
  rw [← R.presented_kernel ν] at hm
  have he : R.coefficients ν (u * (D.gen x.val -
      algebraMap ℂ D.U ((ν-R.rho) (B.pr x)))) = 0 := by
    apply (R.presentedBasis ν).repr.map_eq_zero_iff.mpr
    exact hm
  rwa [mul_sub,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,
    map_sub,map_smul,sub_eq_zero] at he

end BMSZ.Counting.Continuation.AV.Flag.Roots
