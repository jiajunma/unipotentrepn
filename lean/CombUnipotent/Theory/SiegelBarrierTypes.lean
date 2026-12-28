import CombUnipotent.Theory.SiegelBarrierCells
import CombUnipotent.Theory.GoodIntegralOscillatorCWDense
import CombUnipotent.Theory.SiegelTypesLine

/-! # Finite compact vectors in a strict inclusion of closed subrepresentations -/

noncomputable section

namespace BMSZ.Theory.SiegelBarrier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelResidual
open GoodIntegral.OscillatorChoice.Rallis

variable {R : ClassicalGroup} {L : Sections R} {M N V W : Submodule ℂ L.X}

def Stable (L : Sections R) (V : Submodule ℂ L.X) : Prop :=
  ∀ k : R.native.K, ∀ x ∈ V, L.τ k.val x ∈ V

structure Simple (L : Sections R) (V : Submodule ℂ L.X) : Prop where
  stable : Stable L V
  finite : FiniteDimensional ℂ V
  nonzero : V ≠ ⊥
  simple : ∀ W ≤ V, Stable L W → W ≠ ⊥ → V ≤ W

theorem simple_in (hs : Stable L V) (hf : FiniteDimensional ℂ V) (hv : V ≠ ⊥) :
    ∃ W ≤ V, Simple L W := by
  let f (W : Submodule ℂ L.X) := finrank ℂ W
  let S := {W | W ≤ V ∧ Stable L W ∧ W ≠ ⊥}
  obtain ⟨W,⟨hw,ha,hb⟩,hmin⟩ := (measure f).wf.has_min S ⟨V,le_rfl,hs,hv⟩
  have hwf := Submodule.finiteDimensional_of_le hw
  refine ⟨W,hw,ha,hwf,hb,fun T ht ht' hn ↦ ?_⟩
  by_contra h
  exact hmin T ⟨ht.trans hw,ht',hn⟩ (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge ht h))

theorem witness (h : CW.ModuleOf R L.τ) (hM : Subrepresentation L.τ M)
    (hN : Subrepresentation L.τ N) (hlt : M < N) :
    ∃ z ∈ N, z ∉ M ∧ FiniteOrbit R.native.K.subtype L.τ z := by
  have hd := (h.sub N hN.1 hN.2).dense
  by_contra! e
  apply hlt.not_ge
  intro x hx
  have h' : (Decay.finiteSpace R.native.K.subtype (restricted L.τ N hN.2) : Set N) ⊆
      {v | v.val ∈ M} := by
    intro v hv
    by_contra hn
    exact e v v.prop hn (FiniteOrbit.map (σ := restricted L.τ N hN.2) N.subtypeL
      (fun _ _ ↦ rfl) hv)
  exact closure_minimal h' (hM.1.preimage continuous_subtypeVal) (hd ⟨x,hx⟩)

theorem finite_in (h : CW.ModuleOf R L.τ) (hM : Subrepresentation L.τ M)
    (hN : Subrepresentation L.τ N) (hlt : M < N) :
    ∃ V ≤ N, Stable L V ∧ FiniteDimensional ℂ V ∧ ¬ V ≤ M := by
  obtain ⟨z,hz,hn,hf⟩ := witness h hM hN hlt
  let S := Set.range fun k ↦ L.τ (R.native.K.subtype k) z
  refine ⟨Submodule.span ℂ S,Submodule.span_le.mpr ?_,?_,hf,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact hN.2 _ _ hz
  · intro k x hx
    refine (show Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap (L.τ k.val).toLinearMap
      from Submodule.span_le.mpr ?_) hx
    rintro _ ⟨a,rfl⟩
    apply Submodule.subset_span
    refine ⟨k*a,?_⟩
    simp only [map_mul]
    rfl
  intro he
  apply hn
  apply he
  apply Submodule.subset_span
  exact ⟨1,by simp only [map_one]; rfl⟩

end BMSZ.Theory.SiegelBarrier
