import CombUnipotent.Symmetric.MarkedSimpleOrbit

/-! # Continuous intertwiners and scalar actions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory BMSZ.Counting.Symmetric.Marked BMSZ.Counting.Symmetric.Marked.FiniteIrrep

theorem equivariant_symm {G : Type} [Group G] (X Y : Action G)
    (h : ∃ e : X.V ≃L[ℂ] Y.V, ∀ g v, e (X.act g v) = Y.act g (e v)) :
    ∃ e : Y.V ≃L[ℂ] X.V, ∀ g v, e (Y.act g v) = X.act g (e v) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  intro g v
  apply e.injective
  rw [e.apply_symm_apply, he g (e.symm v), e.apply_symm_apply]

theorem equivariant_trans {G : Type} [Group G] (X Y : Action G) (Z : Action G)
    (h : ∃ e : X.V ≃L[ℂ] Y.V, ∀ g v, e (X.act g v) = Y.act g (e v))
    (k : ∃ e : Y.V ≃L[ℂ] Z.V, ∀ g v, e (Y.act g v) = Z.act g (e v)) :
    ∃ e : X.V ≃L[ℂ] Z.V, ∀ g v, e (X.act g v) = Z.act g (e v) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  refine ⟨e.trans f, ?_⟩
  intro g v
  exact (congrArg f (he g v)).trans (hf g (e v))

theorem equivariant_nonzero {G : Type} [Group G] (X Y : Action G) (hx : X.Simple)
    (h : ∃ e : X.V ≃L[ℂ] Y.V, ∀ g v, e (X.act g v) = Y.act g (e v)) :
    ∃ f : X.V →L[ℂ] Y.V, X.Intertwines Y f ∧ f ≠ 0 := by
  obtain ⟨e, he⟩ := h
  haveI : Nontrivial X.V := hx.1
  refine ⟨e.toContinuousLinearMap, ?_, ?_⟩
  · intro g v
    exact he g v
  · intro hf
    obtain ⟨x, hx'⟩ := exists_ne (0 : X.V)
    have hex : e x = 0 := by
      have hEval := congrArg (fun f : X.V →L[ℂ] Y.V => f x) hf
      simpa using hEval
    apply hx'
    exact e.injective (by simpa using hex)

theorem simple_line_iff {G : Type} [Group G] [IsMulCommutative G] (X : Action G)
    [FiniteDimensional ℂ X.V] (hx : X.Simple) (χ : G →* ℂ) :
    (ofSimple X hx).classOf = (FiniteIrrep.line χ).classOf ↔ ∀ g v, X.act g v = χ g • v := by
  rw [(ofSimple X hx).class_iff (FiniteIrrep.line χ), character_line]
  constructor
  · intro h g v
    rw [← h]
    exact (ofSimple X hx).character_apply g v
  · intro h
    apply (ofSimple X hx).character_unique
    intro g v
    exact h g v

theorem simple_eval_continuous {G : Type} [Group G] [IsMulCommutative G] [TopologicalSpace G]
    (X : Action G) [FiniteDimensional ℂ X.V] (hx : X.Simple)
    (hc : ∀ v, Continuous fun g ↦ X.act g v) :
    Continuous (fun t : G × X.V ↦ X.act t.1 t.2) := by
  have h : (fun t : G × X.V ↦ X.act t.1 t.2) =
      (fun t : G × X.V ↦ (ofSimple X hx).character t.1 • t.2) := by
    funext t
    exact (ofSimple X hx).character_apply t.1 t.2
  rw [h]
  exact ((character_continuous X hx hc).comp continuous_fst).smul continuous_snd

theorem class_line_inverse {G : Type} [Group G] [IsMulCommutative G] (p : IrrepClasses G) :
    (ofSimple (lineAction (FiniteIrrep.characterEquiv G p)) (lineAction_simple _)).classOf = p := by
  rw [lineAction_class]
  exact (FiniteIrrep.characterEquiv G).symm_apply_apply p

theorem simple_value_iff {G : Type} [Group G] [IsMulCommutative G] (X : Action G)
    [FiniteDimensional ℂ X.V] (hx : X.Simple) (z : G) (c : ℂ) :
    FiniteIrrep.characterEquiv G (ofSimple X hx).classOf z = c ↔ ∀ v, X.act z v = c • v := by exact (ofSimple X hx).character_at z c

theorem class_continuous_iff {G : Type} [Group G] [IsMulCommutative G] [TopologicalSpace G]
    (X : Action G) [FiniteDimensional ℂ X.V] (hx : X.Simple) :
    Continuous (FiniteIrrep.characterEquiv G (ofSimple X hx).classOf) ↔ ∀ v, Continuous fun g ↦ X.act g v := by
  constructor
  · intro h v
    have heq : (fun g : G ↦ X.act g v) =
        (fun g : G ↦ (ofSimple X hx).character g • v) := by
      funext g
      exact (ofSimple X hx).character_apply g v
    rw [heq]
    exact h.smul continuous_const
  · intro hc
    exact character_continuous X hx hc

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
