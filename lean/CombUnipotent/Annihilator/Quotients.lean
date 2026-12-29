import CombUnipotent.Annihilator.Simple
import Mathlib.RingTheory.Finiteness.Basic

/-! # A simple quotient in the differentiated category -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall
open scoped Classical


/-- Turn a left module into the differentiated representation used throughout. -/
def differentiated (R V : Type) [Ring R] [Algebra ℂ R]
    [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V] : Fibre R where
  V := V
  d := Algebra.lsmul ℂ ℂ V

/-- Stable complex subspaces of a simple left module are trivial. -/
theorem simple_differentiated (R V : Type) [Ring R] [Algebra ℂ R]
    [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    [IsSimpleModule R V] : (differentiated R V).Simple := by
  refine ⟨IsSimpleModule.nontrivial R V, ?_⟩
  intro W h
  let U : Submodule R V := {
    carrier := {v | v ∈ W}
    zero_mem' := W.zero_mem
    add_mem' := W.add_mem
    smul_mem' := h }
  rcases eq_bot_or_eq_top U with hU | hU
  · exact Or.inl (bot_unique fun v hv ↦
      (Submodule.mem_bot (R := R) (M := V)).mp (hU.le hv))
  · exact Or.inr (top_unique fun v _ ↦ hU.ge Submodule.mem_top)

/-- Convert the stated spanning condition into finite generation over R. -/
theorem finite_differentiated {R : Type} [Ring R] [Algebra ℂ R] (M : Fibre R) (h : Generated M) :
    let _ : Module R M.V := Module.compHom M.V M.d.toRingHom
    Module.Finite R M.V := by
  let _ : Module R M.V := Module.compHom M.V M.d.toRingHom
  let _ : IsScalarTower ℂ R M.V := IsScalarTower.of_algebraMap_smul fun c v ↦ by
    change M.d (algebraMap ℂ R c) v = c • v
    rw [M.d.commutes]
    rfl
  obtain ⟨s,hs⟩ := h
  refine ⟨s,top_unique ?_⟩
  have hle : (⊤ : Submodule ℂ M.V) ≤
      (Submodule.span R (s : Set M.V)).restrictScalars ℂ := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨r,v,hv,rfl⟩
    exact (Submodule.span R (s : Set M.V)).smul_mem r (Submodule.subset_span hv)
  exact fun v _ ↦ hle (Submodule.mem_top (x := v))

/-- A nonzero finitely generated module admits a simple quotient. -/
theorem simpleQuotients (R : Type) [Ring R] [Algebra ℂ R] : SimpleQuotients R := by
  intro M h hfg
  let _ : Module R M.V := Module.compHom M.V M.d.toRingHom
  let _ : IsScalarTower ℂ R M.V := IsScalarTower.of_algebraMap_smul fun c v ↦ by
    change M.d (algebraMap ℂ R c) v = c • v
    rw [M.d.commutes]
    rfl
  let _ : Module.Finite R M.V := finite_differentiated M hfg
  obtain ⟨I,hI,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M.V)).resolve_left bot_ne_top
  let _ : IsSimpleModule R (M.V ⧸ I) := isSimpleModule_iff_isCoatom.mpr hI
  exact ⟨⟨differentiated R (M.V ⧸ I),simple_differentiated R (M.V ⧸ I),
    I.mkQ.restrictScalars ℂ,I.mkQ_surjective,fun r v ↦ I.mkQ.map_smul r v⟩⟩

end BMSZ.Counting.Continuation.AV
