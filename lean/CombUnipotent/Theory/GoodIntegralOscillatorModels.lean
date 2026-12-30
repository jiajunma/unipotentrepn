import CombUnipotent.Theory.GoodIntegralOscillatorAction
import CombUnipotent.Theory.GoodOscillatorWeakCategory

/-! # The dual pair catalog with the canonical oscillator and all valid pairs -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis (Kind Model)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.Heisenberg Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Module

namespace OscillatorChoice

attribute [local instance] ClassicalGroup.locally

variable {S A U R : ClassicalGroup}

variable {D : LocalData} {M : Models} (b : Catalog D M)

/-- The underlying groups, smooth representatives and their labels are
unchanged. The action off the domain of valid pairs is never used. -/
def models : Models where
  G := M.G
  A := M.A
  rep := M.rep
  valid := M.valid
  atlas := M.atlas
  pair s z w := Parameter.Valid s z ∧ Parameter.Valid s.dual w
  W s z w :=
    if h : Parameter.Valid s z ∧ Parameter.Valid s.dual w then
      realFormAction (b s z h.1) (b s.dual w h.2)
    else GLUnitary.line 1

def catalog : Catalog D (models b) := fun s z h ↦
  let f := b s z h
  { base := f.base
    kind := f.kind
    signs := f.signs
    group := f.group
    cover := f.cover
    R := f.R
    presentation := f.presentation
    Z := f.Z
    dirs := f.dirs
    add := f.add
    neg := f.neg
    center := f.center
    F := f.F
    input := f.input
    hc := f.hc
    eval := f.eval
    product := f.product
    adj := f.adj
    fixed := f.fixed
    pfaffian := f.pfaffian }

theorem pairs : Catalog.Pairs (models b) :=
  Catalog.pairs (M := models b) fun _ _ _ h k ↦ ⟨h,k⟩

theorem on_pair {s : Kind} {z w : Signs} (h : Parameter.Valid s z)
    (k : Parameter.Valid s.dual w) :
    (models b).W s z w = realFormAction (b s z h) (b s.dual w k) := by
  unfold models
  dsimp only
  rw [dite_eq_left ⟨h,k⟩]

theorem nontrivial_model (l : ℕ) : Nontrivial (Model l) := by
  refine ⟨Vacuum.vector l,0,fun h ↦ ?_⟩
  have e := Heisenberg.unit l
  rw [h,pairing_wave,map_zero,inner_zero_left] at e
  exact zero_ne_one e

theorem nonzero : GoodSingleton.Nonzero (models b) := by
  intro s h
  rw [on_pair b h.1 h.2]
  exact ⟨nontrivial_model _,Two.model_poly _⟩

end OscillatorChoice

end BMSZ.Theory.GoodIntegral
