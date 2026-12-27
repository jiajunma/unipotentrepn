import CombUnipotent.Theory.LiftPlan

/-! # One associated cycle and one primitive ideal per packet and real form -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist _root_.ILS

/-- Erase the *prediction* for a single parameter. The group,
cycle theory, differential operators and primitive ideal are unchanged. -/
abbrev background (S : Stage) : Stage := { S with cycle := 0 }

/-- Choose a single model for each partition and real form used in the proof.
The class label type and the groups are those of the Howe tower. -/
structure Charts (T : Tower) where
  models : Set Stage
  fixed : ∀ {S R : Stage}, S ∈ models → R ∈ models →
    S.rows = R.rows → S.sig.kind = R.sig.kind → S.signs = R.signs → S = R
  coords : ∀ {S : Stage}, S ∈ models → S.G ≃* T.G S.sig.kind S.signs

namespace Charts
variable {T : Tower} (C : Charts T) {S : Stage} {a : T.A}
  {X : Smooth S} {v w : MarkedCycle} {xs : DualPart} {s : Kind} {z : Signs}

/-- The action of the fixed class representative in the chosen coordinates. -/
def action (h : S ∈ C.models) (a : T.A) :
    S.G →* ((T.rep S.sig.kind S.signs a).V →L[ℂ] (T.rep S.sig.kind S.signs a).V) where
  toFun g := ⟨(T.rep S.sig.kind S.signs a).act (C.coords h g),
    (T.rep S.sig.kind S.signs a).cont _⟩
  map_one' := by
    ext x
    change (T.rep S.sig.kind S.signs a).act (C.coords h 1) x = x
    rw [map_one,map_one]
    rfl
  map_mul' g k := by
    ext x
    change (T.rep S.sig.kind S.signs a).act (C.coords h (g*k)) x = _
    rw [map_mul,map_mul]
    rfl

/-- Membership in the smooth category and an actual intertwiner, using
the same group coordinates for all classes at this real form. -/
def Presents (X : Smooth S) (a : T.A) : Prop :=
  ∃ h : background S ∈ C.models, a ∈ T.cw S.sig.kind S.signs ∧
    ∃ i : Presentation X (T.rep S.sig.kind S.signs a), i.group = C.coords h

/-- A class is special unipotent if it has a representative with the
specified annihilator and the required deck character. -/
def Belongs (xs : DualPart) (s : Kind) (z : Signs) (a : T.A) : Prop :=
  ∃ (S : Stage) (X : Smooth S), S.rows = xs ∧ S.sig.kind = s ∧ S.signs = z ∧
    C.Presents X a ∧ Special X

abbrev Unip (xs : DualPart) (s : Kind) (z : Signs) := {a : T.A // C.Belongs xs s z a}

/-- This relation reads the invariant on the fixed representative.
The predicted cycle does not enter its definition. -/
def Has (xs : DualPart) (s : Kind) (z : Signs) (a : T.A) (v : MarkedCycle) : Prop :=
  ∃ (S : Stage) (h : S ∈ C.models), S.rows = xs ∧ S.sig.kind = s ∧ S.signs = z ∧
    S.cycles.has (C.action h a) v

def ac (xs : DualPart) (s : Kind) (z : Signs) (a : T.A) : MarkedCycle :=
  if h : ∃ v, C.Has xs s z a v then h.choose else 0

variable {C}

theorem Has.unique (h : C.Has xs s z a v) (k : C.Has xs s z a w) : v = w := by
  obtain ⟨S,hS,hx,hs,hz,hu⟩ := h
  obtain ⟨R,hR,kx,ks,kz,ku⟩ := k
  have hr := C.fixed hS hR (hx.trans kx.symm) (hs.trans ks.symm) (hz.trans kz.symm)
  subst R
  exact S.cycles.unique hu ku

theorem Has.read (h : C.Has xs s z a v) : C.ac xs s z a = v := by
  unfold ac
  split
  · rename_i e
    exact e.choose_spec.unique h
  · exact absurd ⟨v,h⟩ ‹¬ ∃ v, C.Has xs s z a v›

theorem Presents.has (h : C.Presents X a) (hv : S.cycles.has X.π v) :
    C.Has S.rows S.sig.kind S.signs a v := by
  obtain ⟨hS,_,i,hi⟩ := h
  refine ⟨background S,hS,rfl,rfl,rfl,?_⟩
  obtain ⟨u,w,hu,hw,e⟩ := S.cycles.exact (r := C.action hS a) hv
    i.e.toContinuousLinearMap i.e.isOpenMap i.e.surjective (by
      intro g x
      exact (i.comm g x).trans (by rw [hi]; rfl))
  have hk : Subsingleton (LinearMap.ker i.e.toContinuousLinearMap.toLinearMap) :=
    Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr i.e.injective)
  have hz : u = 0 := @Associated.zero _ _ S.cycles _ _ _ _ hk _ _ hu
  rw [hz,zero_add] at e
  exact e.symm ▸ hw

theorem Presents.irr (h : C.Presents X a) (hs : Special X) : T.Irr S.sig.kind S.signs a := by
  obtain ⟨_,hc,i,_⟩ := h
  exact ⟨hc,i.simple hs.nonzero hs.simple⟩

theorem Presents.unitary (h : C.Presents X a) (hu : Unitary X) :
    UnitaryLift.Unitarizable (T.rep S.sig.kind S.signs a) := by
  obtain ⟨_,_,i,_⟩ := h
  obtain ⟨_,hb⟩ := hu
  exact i.unitary hb

theorem Belongs.irr (h : C.Belongs xs s z a) : T.Irr s z a := by
  obtain ⟨S,X,_,rfl,rfl,hi,hX⟩ := h
  exact hi.irr hX

end Charts

end BMSZ.Theory
