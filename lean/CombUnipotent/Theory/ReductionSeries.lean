import CombUnipotent.Theory.ReductionIdentity
import CombUnipotent.Unitary.Series

/-! # A single Jordan–Hölder coefficient gives an actual topological intertwiner -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open PacketWeight
open Topology

namespace Action
variable {G : Type} [Group G] {X Y Z : Action G}

/-- A topological, equivariant identification. -/
structure Match (Y X : Action G) where
  f : Y.V →L[ℂ] X.V
  intertwines : Y.Intertwines X f
  top : IsEmbedding f
  onto : Function.Surjective f

end Action

/-- Invert the projection in the short exact sequence when the
previous term is zero. Openness gives continuity of the inverse. -/
def UnitaryLift.ShortExact.match_of_zero {G : Type} [Group G] {Y X Z : Action G}
    (e : UnitaryLift.ShortExact Z X Y) (h : Subsingleton Z.V) : Action.Match Y X := by
  let u := LinearEquiv.ofBijective e.q.toLinearMap ⟨e.injective h,e.onto⟩
  have hc : Continuous u.symm := by
    rw [(e.openMap.isQuotientMap e.q.continuous e.onto).continuous_iff]
    change Continuous (u.symm ∘ u)
    simp only [Function.comp_def,u.symm_apply_apply]
    exact continuous_id
  let v : Y.V ≃L[ℂ] X.V := ⟨u.symm,hc,e.q.continuous⟩
  refine ⟨v.toContinuousLinearMap,?_,v.toHomeomorph.isEmbedding,v.surjective⟩
  intro g y
  apply u.injective
  change u (u.symm (Y.act g y)) = e.q (X.act g (u.symm y))
  rw [u.apply_symm_apply,e.proj]
  exact congrArg (Y.act g) (u.apply_symm_apply y).symm

namespace Tower
variable {T : Tower} {s : Kind} {z : Signs}

/-- The irreducible factors of a composition series. They are
indexed by ambient classes, before imposing the orbit condition. -/
inductive Factors (T : Tower) (s : Kind) (z : Signs) :
    Action (T.G s z) → (T.A →₀ ℕ) → Prop where
  | zero {X : Action (T.G s z)} (h : Subsingleton X.V) : Factors T s z X 0
  | step {X Z : Action (T.G s z)} {w : T.A →₀ ℕ} (a : T.A) (ha : T.Irr s z a)
      (e : UnitaryLift.ShortExact Z X (T.rep s z a)) (tail : Factors T s z Z w) :
      Factors T s z X (atom a + w)

namespace Factors
variable {X : Action (T.G s z)} {w : T.A →₀ ℕ} {a : T.A}

theorem no_tail (h : T.Factors s z X w) (hw : w = 0) : Subsingleton X.V := by
  cases h with
  | zero h => exact h
  | step b _ _ _ =>
    have := DFunLike.congr_fun hw b
    simp [atom] at this

theorem simple_subobject (h : T.Factors s z X w) (hw : w = atom a) :
    Nonempty (Action.Match (T.rep s z a) X) := by
  cases h with
  | zero h =>
    have := DFunLike.congr_fun hw a
    simp [atom] at this
  | @step X Z p b _ e tail =>
    have he : b = a := by
      by_contra hn
      have := DFunLike.congr_fun hw b
      simp [atom,Ne.symm hn] at this
    subst b
    have hp : p = 0 := add_left_cancel (hw.trans (add_zero _).symm)
    exact ⟨e.match_of_zero (tail.no_tail hp)⟩

end Factors

theorem factors_of_series {x : T.A}
    (b : UnitaryLift.Series (T.rep s z) (T.cw s z) x) :
    ∃ w, T.Factors s z (T.rep s z x) w := by
  induction b with
  | zero h => exact ⟨_,.zero h⟩
  | step hu hx hy e h tail ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨_,.step _ ⟨hy,h⟩ e hw⟩

end Tower

end BMSZ.Theory
