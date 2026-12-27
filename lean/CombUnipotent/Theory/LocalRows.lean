import CombUnipotent.Analysis.IntegralTenRealForms

/-! # Classical inputs attached to one oscillator row, before the induction -/

noncomputable section

namespace BMSZ.Theory
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
  Analysis.QuotientDual Analysis.Symplectic

/-- Infinitesimal coordinates and open-orbit tests. No statement about
any representation belongs to the choice of tests. -/
structure OrbitFrame (S : Stage) where
  J : Type
  [fintype : Fintype J]
  P : Paths S.V S.G J
  orbit : DualPart
  ranks : OrbitRanks S.V orbit

attribute [instance] OrbitFrame.fintype

namespace OrbitFrame
variable {S : Stage} (u : OrbitFrame S)

def PrimitiveTheory : Prop :=
  Primitive S.cycles S.dirs S.native.K.subtype S.center.incl (S.center.character S.rows)
    S.ideal u.P u.ranks

def category (h : u.PrimitiveTheory) : Category S :=
  { J := u.J, P := u.P, orbit := u.orbit, ranks := u.ranks, primitive := h }

end OrbitFrame

variable {S A : Stage} {x : ℕ} {X : Smooth A}

/-- Specify the two oscillator actions and the transpose convention,
leaving the theorem on the transfer of central characters separate. -/
structure RowFrame (t : Theta S X x) where
  tests : OrbitFrame S
  w : S.R →ₐ[ℂ] Module.End ℂ (Analysis.Model t.l)
  w' : A.R →ₐ[ℂ] Module.End ℂ (Analysis.Model t.l)
  left : Compatible S.dirs (target t.Ω).act w
  right : Compatible A.dirs (rightAction t.Ω) w'
  op : Antipode A.dirs
  transpose : A.center.Transpose op

namespace RowFrame
variable {t : Theta S X x} (r : RowFrame t)

def Transfer : Prop := Nonempty (Przebinda S.center A.center r.w r.w')

def Filtered : Prop :=
  ∃ L : Layers S.V t.space, Layers.Good r.tests.P S.native.K.subtype t.output L

def FiniteTypes (t : Theta S X x) : Prop :=
  IrreducibleMultiplicity S.native.K.subtype t.output

theorem Filtered.finiteTypes {r : RowFrame t} (h : r.Filtered) : FiniteTypes t := by
  obtain ⟨_, g⟩ := h
  exact t.filtered_finite g

/-- Howe is used on the source action after the inner character twist. -/
def Quotients (t : Theta S X x) : Prop :=
  Nontrivial X.E → Analysis.Positive.Irreducible (fun g ↦ (t.input g).toLinearMap) →
    Genuine A.native.defining t.input → JointHowe t.Ω t.input

def theory (hp : r.tests.PrimitiveTheory) (hc : r.Transfer)
    (hg : r.Filtered) (hh : Quotients t) : t.Theory where
  central := ⟨r.w,r.w',r.left,r.right,r.op,r.transpose,hc.some⟩
  cat := r.tests.category hp
  filtration := hg.choose
  good := hg.choose_spec
  howe := hh

end RowFrame

end BMSZ.Theory
