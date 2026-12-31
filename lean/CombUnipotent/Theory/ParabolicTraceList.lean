import CombUnipotent.LocalData
import CombUnipotent.Theory.ParabolicTraceRealization

/-! # Removing normalized character identities from an arbitrary local list -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open WavefrontRow.Incidence.Germs.Column
open scoped Classical

variable (E : LocalData)

/-- Actual section models for the indicated parabolics of the old list.
Different parabolics may have different topologies and Haar measures. -/
abbrev Realizations :=
  ∀ {M G : Type} [_root_.Group M] [_root_.Group G] (p : Parabolic M G),
    p ∈ E.traceModels M G → Realization p

variable (r : Realizations E)

/-- The two ordinary character problems attached to each normalized model. -/
inductive Used : CharacterModel → Prop where
  | model {M G : Type} [_root_.Group M] [_root_.Group G] (p : Parabolic M G)
      (hp : p ∈ E.traceModels M G) (Q : CharacterModel)
      (h : Q ∈ (r p hp).characters) : Used Q

def erase : LocalData := {E with traceModels := fun _ _ ↦ ∅}

def onGroups : LocalData :=
  { erase E with regularModels := E.regularModels ∪ {Q | Used E r Q} }

theorem no_trace (M G : Type) [_root_.Group M] [_root_.Group G] :
    (onGroups E r).traceModels M G = ∅ := rfl

theorem onGroups_iff : LocalData.RegularTraceOn (onGroups E r) ↔
    LocalData.RegularTraceOn E ∧ ∀ Q, Used E r Q → Q.Valid := by
  constructor
  · intro a
    exact ⟨fun Q h ↦ a Q (.inl h), fun Q h ↦ a Q (.inr h)⟩
  rintro ⟨a,h⟩ Q e
  exact Or.elim e (a Q) (h Q)

theorem recover (a : LocalData.RegularTraceOn (onGroups E r)) :
    LocalData.NormalizedTraceOn E :=
  fun p hp ↦ (r p hp).formula fun Q e ↦ a Q (.inr (.model p hp Q e))

/-- For empty trace domains the replacement adds no assumptions. -/
theorem unchanged (h : ∀ M G : Type, ∀ [_root_.Group M] [_root_.Group G],
    E.traceModels M G = ∅) :
    (onGroups E r).regularModels = E.regularModels := by
  ext Q
  refine ⟨fun q ↦ ?_,Or.inl⟩
  rcases q with a|b
  · exact a
  cases b with
  | model p hp Q e =>
    rw [h] at hp
    exact False.elim hp

end BMSZ.Theory.CharacterSpace.Parabolic
