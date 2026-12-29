import CombUnipotent.Howe.PairedHead
import CombUnipotent.Analysis.IntegralTenTransport

/-!
# Detecting the kernel on a specified smooth quotient in JAMS 10.9

Use a single category of representations bounded by the given orbit.
Only simple factors of the actual kernel need to be detected. A lower
bound on the quotient cycle suffices since exactness gives the upper
bound in the reverse direction.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical

variable {G : Type} [Group G] {X Y : Action G}
  {C : Associated.{0} G} {v w : MarkedCycle} {q : X.V →L[ℂ] Y.V}

/-- The positive top-cycle test, restricted to simple quotients of a
specified closed invariant subspace. -/
def Visible (C : Associated.{0} G) {X : Action G} (M : Invariant (operators X)) : Prop :=
  ∀ N : Invariant (operators X), MaximalIn M N →
    ∀ c : MarkedCycle, C.has (onLayer M N) c → c ≠ 0

theorem zero_of_invisible (a : ACC (operators X)) {M : Invariant (operators X)}
    (h : Visible (X := X) C M) (hz : C.has (restricted (operators X) M.val M.prop.2) 0) :
    M.val = ⊥ := by
  by_contra hn
  have ht : zeroSub (operators X) < M :=
    show (⊥ : Submodule ℂ X.V) < M.val from bot_lt_iff_ne_bot.mpr hn
  obtain ⟨N,_,hN⟩ := maximal_in a ht
  obtain ⟨c,hc,hle⟩ := Associated.layer N hz
  exact h N hN c hc (le_antisymm hle (C.effective hc))

theorem cycle_order (e : X.Intertwines Y q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hf : C.has (operators X) v) (hi : C.has (operators Y) w) : w ≤ v := by
  obtain ⟨a,b,ha,hb,he⟩ := C.exact (r := operators Y) hf q ho hs e
  rw [C.unique hi hb,he]
  exact le_add_of_nonneg_left (C.effective ha)

theorem kernel_detected (a : ACC (operators X)) (e : X.Intertwines Y q)
    (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hf : C.has (operators X) v) (hi : C.has (operators Y) w)
    (h : Visible (X := X) C (kernel (t := operators X) (r := operators Y) (q := q) e))
    (le : v ≤ w) : q.ker = ⊥ := by
  have he := le_antisymm le (cycle_order e ho hs hf hi)
  subst w
  exact zero_of_invisible a h (Associated.kernel_null hf hi ho hs e)

theorem projection_iso (a : ACC (operators X)) (e : X.Intertwines Y q)
    (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hf : C.has (operators X) v) (hi : C.has (operators Y) w)
    (h : Visible (X := X) C (kernel (t := operators X) (r := operators Y) (q := q) e))
    (le : v ≤ w) : ∃ i : Action.Match X Y, i.f = q := by
  have hj := LinearMap.ker_eq_bot.mp (kernel_detected a e ho hs hf hi h le)
  exact ⟨⟨q,e,(Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨q.continuous,hj,ho⟩).isEmbedding,hs⟩,rfl⟩

end BMSZ.Theory.Paper.Howe
