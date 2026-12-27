import CombUnipotent.Analysis.IntegralFockEnd
import CombUnipotent.Analysis.IntegralPolarPolynomial

/-! # Extension of polynomial relations from the real form -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular.Expression
open Module MvPolynomial Infinitesimal

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup M] [Module ℂ M] {f : (Coordinate V → ℂ) → M}
  (hf : Expression f) (C : ClassicalSpace V)
include hf

theorem compact_eq (m : M)
    (h : ∀ k ∈ C.compactGroup, f (Infinitesimal.point k.toLinearMap) = m) :
    ∀ g ∈ C.complexK, f (Infinitesimal.point g.toLinearMap) = m := by
  intro g hg
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  obtain ⟨r,hr⟩ := (hf.sub (Expression.constant m)).profile φ
  dsimp only at hr
  rw [← hr]
  apply C.compact_poly r _ g hg
  intro k hk
  change eval (Infinitesimal.point k.toLinearMap) r = _
  rw [hr,h k hk,sub_self,map_zero]

theorem compact_mem (S : Submodule ℂ M)
    (h : ∀ k ∈ C.compactGroup, f (Infinitesimal.point k.toLinearMap) ∈ S) :
    ∀ g ∈ C.complexK, f (Infinitesimal.point g.toLinearMap) ∈ S := by
  intro g hg
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact (hf.post S.mkQ).compact_eq C 0 (fun k hk ↦
    (Submodule.Quotient.mk_eq_zero S).mpr (h k hk)) g hg

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular.Expression
