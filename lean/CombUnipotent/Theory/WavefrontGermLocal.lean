import CombUnipotent.LocalData

/-! # Local character expansions in place of the top induction formula -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic

/-- Geometric checks and membership in the normalized induction model. -/
structure Realized (R : ScopedCharacter) : Prop where
  positive : 0 < finrank ℂ R.J.P
  dimension : finrank ℂ (middle R.J.C R.J.P) = R.J.xs.sum
  columns : second R.J.xs ≤ finrank ℂ R.J.P
  models : ∀ e, (R.π e,R.ρ e) ∈ R.p.models

variable (E : LocalData) (S : Set ScopedCharacter)

def Covers : Prop :=
  ∀ J ∈ E.topFamilies, ∃ R ∈ S, R.J = J ∧ Realized R

inductive TraceAt : ∀ {L G : Type} [Group L] [Group G],
    CharacterSpace.Parabolic L G → Prop where
  | selected (R : ScopedCharacter) (h : R ∈ S) : TraceAt R.p

def noTop : LocalData := {E with topFamilies := ∅}

def withGerms : LocalData :=
  {noTop E with
    germs := E.germs ∪ S
    traceModels := fun _ _ ↦ {p | p ∈ E.traceModels _ _ ∨ TraceAt S p} }

theorem no_induction_formula : (withGerms E S).topFamilies = ∅ := rfl

/-- Restriction to the old requests and the selected charts is exact. -/
theorem separate_iff :
    LocalData.NormalizedTraceOn (withGerms E S) ∧ LocalData.AsymptoticsOn (withGerms E S) ↔
    (LocalData.NormalizedTraceOn E ∧ LocalData.AsymptoticsOn E) ∧
      ∀ R ∈ S, R.Ordinary ∧ R.p.Formula := by
  constructor
  · rintro ⟨ht,ha⟩
    refine ⟨⟨?_, fun R h ↦ ha R (.inl h)⟩, fun R h ↦
      ⟨ha R (.inr h), ht R.p (.inr (.selected R h))⟩⟩
    exact fun p h ↦ ht p (.inl h)
  rintro ⟨⟨ht,ha⟩,b⟩
  constructor
  · intro L G _ _ p h
    rcases h with h|h
    · exact ht p h
    cases h with
    | selected R hR => exact (b R hR).2
  rintro R (h|h)
  · exact ha R h
  exact (b R h).1

theorem restore (t : LocalData.NormalizedTraceOn (withGerms E S))
    (a : LocalData.AsymptoticsOn (withGerms E S)) (w : Covers E S) :
    LocalData.TopWavefrontOn E := by
  have b := ((separate_iff E S).mp ⟨t,a⟩).2
  intro J h
  obtain ⟨R,hR,rfl,g⟩ := w J h
  exact R.equation g.positive g.dimension g.columns (b R hR).2 g.models (b R hR).1

end BMSZ.Theory.WavefrontRow.Incidence.Germs
