import CombUnipotent.Analysis.IntegralTenRealForms
import CombUnipotent.Analysis.IntegralFockNative
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.Analysis.IntegralCompactPrimitive
import CombUnipotent.CountingProof.FixedCount
import CombUnipotent.Orbit.BVFull

/-! # Classical inputs attached to one oscillator row, before the induction -/

noncomputable section

namespace BMSZ.Theory
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
  Analysis.QuotientDual Analysis.Symplectic

/-- Use the actual finite cover, with its lifted matrix directions
and the open points of the Barbasch--Vogan dual of the stage. -/
structure OrbitFrame (S : Stage) : Type where
  finite : (S.native.cover.proj.ker : Set S.G).Finite

namespace OrbitFrame
variable {S : Stage} (u : OrbitFrame S)

abbrev P := S.native.paths u.finite
open DualPart Orbit Counting

/-- The full dual partition includes bad-parity rows. Taking the column
lengths of its diagram removes possible terminal zeros after collapse. -/
abbrev orbit (_u : OrbitFrame S) :=
  (diagram (bvFull S.rows (root S.sig.kind))
    (bvFull_sorted _ (List.sortedGE_iff_pairwise.mpr S.sorted) _)).colLens

theorem orbit_column (j : ℕ) :
    u.orbit.getD j 0 = (bvFull S.rows (root S.sig.kind)).getD j 0 := by
  rw [orbit,YoungDiagram.colLens_getD,column_diagram]

theorem orbit_good (h : OrbitInput S.rows (root S.sig.kind)) :
    u.orbit = bvCols S.rows (root S.sig.kind) := by
  rw [orbit,bvFull_good h,bvDiagram_columns]

abbrev ranks := Cycle.orbitRanks S.space u.orbit

open Orbit.MYD in
def Reads : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : S.G →* (X →L[ℂ] X)} {v}, S.cycles.has t v →
    ∀ F : Layers S.V X, Layers.Good u.P S.native.K.subtype t F → u.ranks.reads F.Gr (forget v)

def PrimitiveTheory : Prop :=
  PolynomialImage.Annihilators S u.P u.ranks

def category (h : u.PrimitiveTheory) (hr : u.Reads) : Category S :=
  { J := _, P := u.P, orbit := u.orbit, ranks := u.ranks, primitive := ⟨hr,h.bk,h.vogan⟩ }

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

def theory (hp : r.tests.PrimitiveTheory) (hr : r.tests.Reads) (hc : r.Transfer)
    (hg : r.Filtered) (hh : Quotients t) : t.Theory where
  central := ⟨r.w,r.w',r.left,r.right,r.op,r.transpose,hc.some⟩
  cat := r.tests.category hp hr
  filtration := hg.choose
  good := hg.choose_spec
  howe := hh

end RowFrame

end BMSZ.Theory
