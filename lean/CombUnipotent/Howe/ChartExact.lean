import CombUnipotent.Howe.ChangeGroups
import CombUnipotent.Theory.GoodCoinvariantLength

/-! # Exact sequences and length under a change of group coordinates -/

noncomputable section
namespace BMSZ.Theory
open Langlands (pull)
open UnitaryLift (ShortExact)

namespace GoodCoinvariant

theorem undo_chart {G H : Type} [Group G] [Group H] (i : G ≃* H) (X : Action H) :
    pull i.symm.toMonoidHom (pull i.toMonoidHom X) = X := by
  have e : (X.act.comp i.toMonoidHom).comp i.symm.toMonoidHom = X.act := by
    ext g
    simp
  unfold pull
  simp only [e]

variable {C D : Category}

def chart_exact (i : D.G ≃* C.G) {U X Y : Action C.G} (e : ShortExact U X Y) :
    ShortExact (pull i.toMonoidHom U) (pull i.toMonoidHom X) (pull i.toMonoidHom Y) where
  i := e.i
  q := e.q
  inc g := e.inc (i g)
  proj g := e.proj (i g)
  closed := e.closed
  openMap := e.openMap
  onto := e.onto
  exactness := e.exactness

theorem chart_length (i : C.G ≃* D.G)
    (m : ∀ X, X ∈ D.cw ↔ pull i.toMonoidHom X ∈ C.cw)
    (h : C.FiniteLength) : D.FiniteLength := by
  have f : ∀ X ∈ C.cw, pull i.symm.toMonoidHom X ∈ D.cw := by
    intro X hX
    rw [m,show pull i.toMonoidHom (pull i.symm.toMonoidHom X) = X from undo_chart i.symm X]
    exact hX
  have t : ∀ {X}, Length C X → Length D (pull i.symm.toMonoidHom X) := by
    intro X hX
    induction hX with
    | zero hz => exact .zero hz
    | step hu hx hy e s _ ih =>
      exact .step (f _ hu) (f _ hx) (f _ hy) (chart_exact (C := C) (D := D) i.symm e)
        (simple_pull i.symm s) ih
  intro X hX
  have v := t (h _ ((m X).mp hX))
  rwa [undo_chart] at v

end GoodCoinvariant
end BMSZ.Theory
