import CombUnipotent.Theory.WavefrontFourierCompact

/-! # The two terms of the affine slice -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (hp : Isotropic C P)

def leviConj (k : C.compactGroup) : realBlocks hp →L[ℝ] Chart V :=
  (compactConj k).toContinuousLinearMap.comp (realBlocks hp).subtypeL

def strictConj (p : C.compactGroup × realRadical C P) : Chart V :=
  compactConj p.1 p.2.val

theorem leviConj_continuous : Continuous (leviConj hp) := by
  apply continuous_clm_apply.mpr
  exact fun x ↦ (compactConj_continuous C).clm_apply (continuous_const (y := x.val))

theorem strictConj_continuous :
    Continuous (strictConj (C := C) (P := P)) :=
  ((compactConj_continuous C).comp continuous_fst).clm_apply
    (continuous_subtypeVal.comp continuous_snd)

theorem bounded_action {X H : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [NormedAddCommGroup H] (f : X → H) (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ‖f k‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M,(norm_nonneg _).trans (hM (Classical.arbitrary X) trivial),fun k ↦ hM k trivial⟩

theorem leviConj_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : C.compactGroup, ‖leviConj hp k‖ ≤ M := by
  exact bounded_action (leviConj hp) (leviConj_continuous hp)

theorem slice_add (x : realBlocks hp) (p : C.compactGroup × realRadical C P) :
    leviConj hp p.1 x + strictConj p = act x.val (productVariables C P p) := by
  rw [← compactConj_prod,map_add]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
