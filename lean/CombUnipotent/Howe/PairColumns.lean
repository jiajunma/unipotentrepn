import CombUnipotent.Howe.PairSlices

/-!
# Finite compact columns for both factors of a product

Both factors in a paired quotient transform by the forward action.
The compact operators in the factors need only lie in the simultaneous
closed span with the corresponding oscillator operator.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair
open BMSZ.Howe InducedUnitary

variable {P : Pair} {N : Submodule ℂ P.W.V}

namespace Column
variable (C : P.Column N)

def forward (X : Action P.source.G) : Prop :=
  ∃ e : X.V →L[ℂ] X.V, FiniteDimensional ℂ (LinearMap.range e.toLinearMap) ∧
    ∀ x w, (e x, C.p w) ∈ orbitSpan fun h ↦ (X.act h x, P.W.act (1,h) w)

def finiteTarget (Y : Action P.target.G) : Prop :=
  ∃ r : Y.V →L[ℂ] Y.V, FiniteDimensional ℂ (LinearMap.range r.toLinearMap) ∧
    ∀ y w, (r y, C.q w) ∈ orbitSpan fun g ↦ (Y.act g y, P.W.act (g,1) w)

def bilateral : Prop :=
  (∀ X ∈ P.source.cw, C.forward X) ∧ (∀ Y ∈ P.target.cw, C.finiteTarget Y)

def flip : P.reverse.Column N :=
  ⟨C.v,C.q,C.p,C.right,C.left,C.sourceCyclic,C.targetCyclic⟩

theorem flip_bilateral (h : C.bilateral) : C.flip.bilateral := ⟨h.2,h.1⟩

end Column

structure BilateralDegrees (P : Pair) where
  piece : ℕ → Submodule ℂ P.W.V
  total : Dense ((⨆ d, piece d : Submodule ℂ P.W.V) : Set P.W.V)
  columns : ∀ d, piece d ≤ (P.lower piece d ⊔ Submodule.span ℂ
    {w | ∃ C : P.Column (P.lower piece d), C.bilateral ∧ C.v = w}).topologicalClosure

theorem reverse_lower (D : ℕ → Submodule ℂ P.W.V) (d : ℕ) :
    P.reverse.lower D d = P.lower D d := by
  unfold lower
  congr 1
  ext w
  constructor
  · rintro ⟨i,hi,v,hv,g,h,rfl⟩
    exact ⟨i,hi,v,hv,h,g,rfl⟩
  rintro ⟨i,hi,v,hv,g,h,rfl⟩
  exact ⟨i,hi,v,hv,h,g,rfl⟩

def BilateralDegrees.flip (D : P.BilateralDegrees) : P.reverse.BilateralDegrees where
  piece := D.piece
  total := D.total
  columns d := by
    rw [reverse_lower]
    refine (D.columns d).trans (Submodule.topologicalClosure_mono
      (sup_le_sup_left (Submodule.span_mono ?_) _))
    rintro _ ⟨C,hc,rfl⟩
    exact ⟨C.flip,C.flip_bilateral hc,rfl⟩

namespace Slices
variable {X U : Action P.source.G} {Y Z : Action P.target.G} (b : P.Slices X Y)

theorem ker_closed (x) : IsClosed ((LinearMap.ker (b.B x)) : Set P.W.V) :=
  isClosed_eq (b.contB x) continuous_const

theorem kills_lower {D : ℕ → Submodule ℂ P.W.V} {d : ℕ}
    (h : ∀ i < d, b.Kills (D i)) : b.Kills (P.lower D d) := by
  intro x
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, v, hv, g, k, rfl⟩
  have hz : b.B (x.comp (operators X k)) v = 0 := h i hi _ hv
  change b.B x (P.W.act (g, k) v) = 0
  rw [show (g, k) = (g, 1) * (1, k) by simp, map_mul,
    mul_apply_eq_comp, b.target_act, b.source_act, hz, map_zero]

theorem detects (D : P.BilateralDegrees) (h : b.Nonzero) : ∃ d, ¬b.Kills (D.piece d) := by
  by_contra! hn
  obtain ⟨x, w, hx⟩ := h
  have hle : (⨆ d, D.piece d) ≤ LinearMap.ker (b.B x) := iSup_le fun d ↦ hn d x
  exact hx (closure_minimal (show ((⨆ d, D.piece d : Submodule ℂ P.W.V) : Set P.W.V) ⊆
    (LinearMap.ker (b.B x) : Set P.W.V) from hle) (b.ker_closed x) (D.total w))

/-- The two maps may have different sources and different targets. This
ensures the same first degree is used even before knowing their relation. -/
theorem first (D : P.BilateralDegrees) (h : b.Nonzero) (a : P.Slices U Z) :
    ∃ d, ∃ C : P.Column (P.lower D.piece d), C.bilateral ∧
      b.Kills (P.lower D.piece d) ∧ a.Kills (P.lower D.piece d) ∧
      ((∃ x, b.B x C.v ≠ 0) ∨ ∃ u, a.B u C.v ≠ 0) := by
  classical
  have hs : ∃ d, ¬(b.Kills (D.piece d) ∧ a.Kills (D.piece d)) := by
    obtain ⟨d, hd⟩ := b.detects D h
    exact ⟨d, fun hh ↦ hd hh.1⟩
  let d := Nat.find hs
  have hl (i) (hi : i < d) := not_not.mp (Nat.find_min hs hi)
  have hb := b.kills_lower (fun i hi ↦ (hl i hi).1)
  have ha := a.kills_lower (fun i hi ↦ (hl i hi).2)
  refine ⟨d, ?_⟩
  by_contra hn
  apply Nat.find_spec hs
  constructor
  · intro x
    refine (D.columns d).trans (Submodule.topologicalClosure_minimal _
      (sup_le (hb x) (Submodule.span_le.mpr ?_)) (b.ker_closed x))
    rintro _ ⟨C, hc, rfl⟩
    exact show b.B x C.v = 0 from Classical.byContradiction fun hx ↦ hn ⟨C, hc, hb, ha, .inl ⟨x, hx⟩⟩
  intro u
  refine (D.columns d).trans (Submodule.topologicalClosure_minimal _
    (sup_le (ha u) (Submodule.span_le.mpr ?_)) (a.ker_closed u))
  rintro _ ⟨C, hc, rfl⟩
  exact show a.B u C.v = 0 from Classical.byContradiction fun hu ↦ hn ⟨C, hc, hb, ha, .inr ⟨u, hu⟩⟩

end Slices
end BMSZ.Theory.GoodCoinvariant.Pair
