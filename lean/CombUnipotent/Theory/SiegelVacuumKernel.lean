import CombUnipotent.Theory.SiegelVacuumTest

/-! # Directly descending the integral to the full theta quotient -/

noncomputable section

namespace BMSZ.Theory.SiegelVacuum
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg Analysis.Positive
open MeasureTheory RootDensity QuotientDual ActualMargins Symplectic.Two
open Real (exp exp_pos)

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) {k κ : ℕ}
  (h : Appears S.sig A.sig U.sig k κ)

open StarExact
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul

theorem translated (g : S.G) (x : Model n) :
    average d h (Symplectic.source d.ambient g x) = average d h x := by
  refine LinearMap.ext fun y ↦ ?_
  rw [formula,formula]
  have he (u) : d.ambient.coeff (1,u) (Symplectic.source d.ambient g x) y =
      d.ambient.coeff (1,u*g) x y := by
    simp only [Oscillator.coeff,Implementer.coeff_apply,Symplectic.source,
      ContinuousLinearEquiv.coe_coe,← d.ambient.mul]
    simp
  simp_rw [he]
  have := S.right
  exact integral_mul_right_eq_self (μ := S.dg) (fun u ↦ d.ambient.coeff (1,u) x y) g

theorem relations_le :
    relations (Symplectic.source d.ambient) ≤ (average d h).ker :=
  relations_le_ker _ _ (Pairing.closed_kernel (continuous_average d h)) (translated d h)

theorem adjoint (g : R.G) (x y : Model n) :
    average d h (d.ambient.move.left g x) y = average d h x (d.ambient.move.right g y) := by
  rw [formula,formula]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦
    (d.ambient.move.first g u x y).symm.trans (d.ambient.move.second g u x y))

theorem preserves (g : R.G) :
    (average d h).ker ≤ (average d h).ker.comap (d.ambient.move.left g).toLinearMap := by
  intro x hx
  change average d h (d.ambient.move.left g x) = 0
  apply LinearMap.ext
  intro y
  rw [adjoint,LinearMap.mem_ker.mp hx,LinearMap.zero_apply,LinearMap.zero_apply]

def action (g : R.G) :=
  (average d h).ker.liftQL ((average d h).ker.mkQL.comp (d.ambient.move.left g)) (by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (preserves d h g hx))

variable (ph : d.Phases) (hi : Positive.Irreducible (trivialFull d.ambient))
include ph hi

theorem stage :
    Stage (Symplectic.source d.ambient) (Symplectic.target d.ambient).act
      (average d h).ker.mkQL (action d h) := by
  have hk : IsClosed ((average d h).ker.mkQL.ker : Set (Model n)) := by
    have he : ((average d h).ker.mkQL.ker : Set (Model n)) = (average d h).ker := by
      ext x
      exact Submodule.Quotient.mk_eq_zero _
    rw [he]
    exact Pairing.closed_kernel (continuous_average d h)
  refine stage_of_irreducible (commutes d.ambient) hi (average d h).ker.mkQ_surjective
    (average d h).ker.isOpenMap_mkQ hk ?_ (fun _ _ ↦ rfl)
    (x := vector n) (fun he ↦ detects d h ph ((Submodule.Quotient.mk_eq_zero _).mp he))
  intro g x
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [LinearMap.mem_ker,map_sub,translated,sub_self]

theorem kernel : (average d h).ker = relations (Symplectic.source d.ambient) := by
  rw [← (stage d h ph hi).ker]
  ext x
  exact (Submodule.Quotient.mk_eq_zero _).symm

theorem identified :
    ∃ e : (Model n ⧸ relations (Symplectic.source d.ambient)) ≃L[ℂ] (Model n ⧸ (average d h).ker),
      (∀ x, e ((relations (Symplectic.source d.ambient)).mkQ x) = (average d h).ker.mkQ x) ∧
      ∀ g x, e (trivialFull d.ambient g x) = action d h g (e x) :=
  (stage d h ph hi).iso (commutes d.ambient)

end BMSZ.Theory.SiegelVacuum
