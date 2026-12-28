import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalPositive
import CombUnipotent.Theory.GoodIntegralOscillatorPositive

/-! # The only obstruction to strictness is the kernel of the Rallis pairing -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Orbital
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : Frame R.space} {k : K n} {r κ : ℕ}
  (a : Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

include h ph

theorem zero_iff (D : Frame R.space) (u : Model n) :
    (Average.form d h u u).re = 0 ↔ u ∈ (SiegelVacuum.average d h).ker := by
  rw [Positive.null_iff (positive_form h ph D)]
  constructor
  · intro hx
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun v ↦ ?_)
    have he : Average.form d h u (bar v) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (bar v)
    rw [← Average.symm,Average.formula,bar_bar] at he
    exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp he
  intro hx
  apply (Positive.null_iff (positive_form h ph D) u).mp
  rw [Average.formula,LinearMap.mem_ker.mp hx,LinearMap.zero_apply,Complex.zero_re]

theorem strict_iff (D : Frame R.space) (u : Model n) :
    0 < (Average.form d h u u).re ↔ u ∉ (SiegelVacuum.average d h).ker := by
  rw [← zero_iff h ph D u]
  exact (positive_form h ph D u).1.lt_iff_ne.trans ne_comm

theorem strict_of_kernel (D : Frame R.space)
    (hk : (SiegelVacuum.average d h).ker = relations (Symplectic.source d.ambient)) :
    UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) := by
  have ht := Average.hermitian d h
  refine ⟨ht.cont,ht.symm,?_,ht.invariant⟩
  intro x hx
  obtain ⟨u,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective x
  refine (strict_iff h ph D u).mpr ?_
  rw [hk,← Submodule.Quotient.mk_eq_zero]
  exact hx

theorem strict_of_simple (D : Frame R.space)
    (hi : Positive.Irreducible (trivialFull d.ambient)) :
    UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) :=
  strict_of_kernel h ph D (SiegelVacuum.kernel d h ph hi)

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
