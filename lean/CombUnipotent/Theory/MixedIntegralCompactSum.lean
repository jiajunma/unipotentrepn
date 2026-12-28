import CombUnipotent.Theory.MixedIntegralElementary
import CombUnipotent.Theory.MixedIntegralSimultaneous

/-! # Computing the residual pairing of two elementary inducing vectors -/

noncomputable section

namespace BMSZ.Theory.MixedIntegral
open Filter Topology
open scoped Classical
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodIntegral GoodIntegral.TowerBounds

namespace ElementaryTensor

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {a : T.A}
  {S : Stage} {u : Position C S s z} {h : OrbitInput S.rows (root s)}
  {t : Labels S.rows s z} {Y : Action (T.G s z)}
  {G : Type} [_root_.Group G] (X : Action G) (W : Actual u h t a Y)

abbrev metric : Metric Y :=
  ⟨W.form,W.continuous,W.definite,W.invariant⟩

/-- The first variable of the packet form is linear. The oscillator
coefficient convention therefore reverses the two residual vectors. -/
def process (p q : Term X W) : List ℝ → (W.plan.obj W.R.p).G → ℂ :=
  (expansion W.plan W.R.p q.2.prop p.2.prop).process.choose

theorem process_spec (p q : Term X W) :
    Process W.plan W.R.p q.2.val p.2.val (process X W p q) :=
  (expansion W.plan W.R.p q.2.prop p.2.prop).process.choose_spec

theorem joint (p q : Term X W) :
    ∃ L, Joint W.plan W.R.p q.2.val p.2.val (process X W p q) L :=
  joint_exists (process_spec X W p q)

theorem at_one (p q : Term X W) :
    coefficient (chain W.plan W.R.p) 1 q.2.val p.2.val =
      (metric W).form.B (W.data.i p.2.val) (W.data.i q.2.val) := by
  rw [coefficient,map_one]
  exact (W.data.form_apply _ _ _).symm

variable {X} (A : Metric X)

def packetForm : Hermitian (CompletedTensor X.V Y.V) := (A.product (metric W)).form

theorem packet_continuous :
    Continuous fun p : CompletedTensor X.V Y.V × CompletedTensor X.V Y.V ↦
      (packetForm W A).B p.1 p.2 := (A.product (metric W)).continuous_form

def entry (p q : Term X W) (rs : List ℝ) : ℂ :=
  A.form.B p.1 q.1 * process X W p q rs 1

theorem entry_limit (p q : Term X W) :
    Tendsto (entry W A p q) (radii S.rows.length)
      (𝓝 ((packetForm W A).B (value X W p) (value X W q))) := by
  rw [packetForm,value,value,A.pure,← at_one]
  exact tendsto_const_nhds.mul (at_radii (process_spec X W p q) 1)

def compactRow (p : Term X W) (l : List (Term X W)) (rs : List ℝ) : ℂ :=
  (l.map (fun q ↦ entry W A p q rs)).sum

theorem row_limit (p : Term X W) (l : List (Term X W)) :
    Tendsto (compactRow W A p l) (radii S.rows.length)
      (𝓝 ((packetForm W A).B (value X W p) (total X W l))) := by
  induction l with
  | nil =>
    rw [show total X W [] = 0 from rfl,Hermitian.zero_right]
    exact tendsto_const_nhds
  | cons q l ih =>
    rw [total_cons,Hermitian.add_right]
    exact (entry_limit W A p q).add ih

/-- Only elementary compact integrations and the linear factor are needed. -/
def compactSum (l m : List (Term X W)) (rs : List ℝ) : ℂ :=
  (l.map (fun p ↦ compactRow W A p m rs)).sum

theorem sum_limit (l m : List (Term X W)) :
    Tendsto (compactSum W A l m) (radii S.rows.length)
      (𝓝 ((packetForm W A).B (total X W l) (total X W m))) := by
  induction l with
  | nil =>
    rw [show total X W [] = 0 from rfl,Hermitian.zero_left]
    exact tendsto_const_nhds
  | cons p l ih =>
    rw [total_cons,Hermitian.add]
    exact (row_limit W A p m).add ih

end ElementaryTensor

end BMSZ.Theory.MixedIntegral
