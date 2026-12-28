import CombUnipotent.Theory.WavefrontKMove

/-! # Transformation formula for the compact flag density -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace CompactDomain
variable (p : CompactDomain C P) (k : C.compactGroup) {x : realRadical C P}

theorem move_jacobian (hx : x ∈ p.overlap k) :
    (p.velocity (p.move k x)).jacobian * |(fderiv ℝ (p.move k) x).det| =
      (p.velocity x).jacobian := by
  have ha := p.differential _ (p.move_mem k hx).1
  have hb := (p.differential x hx.1).left k
  have d := p.move_diff k hx
  let l : compactFix C P := ⟨(p.rep (p.move k x))⁻¹ * (k * p.rep x),
    (flagOf_eq_iff_stabilizer _ _).mp (p.move_mem k hx).2⟩
  apply change_jacobian _ _ l
  intro w
  apply change_quotient
  have e : ∀ᶠ t in 𝓝 x, flagOf P (p.rep (p.move k t)) = flagOf P (k * p.rep t) := by
    filter_upwards [(p.open_overlap k).mem_nhds hx] with t ht using (p.move_mem k ht).2
  exact frame_change (f := p.rep ∘ p.move k) (g := fun t ↦ k * p.rep t) w _ _
    (ha.1.comp x d) hb.1 (by
      change fderiv ℝ ((fun t ↦ compactMatrix (p.rep t)) ∘ p.move k) x w = _
      rw [fderiv_comp x ha.1 d,ContinuousLinearMap.comp_apply]
      exact ha.2 _) (hb.2 w) e

end CompactDomain

end BMSZ.Theory.WavefrontRow.Incidence.Germs
