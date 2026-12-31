import CombUnipotent.Howe.AtlasExtension
import CombUnipotent.Howe.RealCatalog
import CombUnipotent.Howe.SmoothAtlas

/-!
# The complete smooth category on the groups of one real catalog

Only the coordinates and single-group data of the input are used at a valid
signature. Outside this range the original representatives are retained.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open Analysis Analysis.SectionTen.InductionStep ClassicalGroup
open DualPart Orbit Counting Counting.BlockSigns Construction
open GoodTower GoodCoinvariant GoodParameter InducedUnitary
open scoped Classical

/-- A local family of representatives and a chart to the fixed group. -/
structure Fiber (H : Type) [Group H] where
  G : Type
  [group : Group G]
  chart : G ≃* H
  A : Type
  rep : A → Action G
  valid : Set A
  atlas : Representatives rep valid

attribute [instance] Fiber.group

variable {D : LocalData} {M : Models} (b : Catalog D M)

/-- The category on the real form chosen by the input catalog. -/
def native {s : Kind} {z : Signs} (f : RealForm D M s z) : Fiber (M.G s z) where
  G := f.base.G
  chart := f.chart
  A := BMSZ.Howe.SmoothTower.Label f.base.G
  rep := BMSZ.Howe.SmoothTower.model f.cover id
  valid := BMSZ.Howe.SmoothTower.admitted f.cover id
  atlas := BMSZ.Howe.SmoothTower.representatives f.cover id Function.injective_id

def fiber (s : Kind) (z : Signs) : Fiber (M.G s z) :=
  if v : Parameter.Valid s z then native (b s z v)
  else
    { G := M.G s z
      chart := MulEquiv.refl _
      A := M.A
      rep := M.rep s z
      valid := M.valid s z
      atlas := M.atlas s z }

abbrev Index := Σ (s : Kind) (z : Signs), (fiber b s z).A

def tag (s : Kind) (z : Signs) : (fiber b s z).A ↪ Index b where
  toFun a := ⟨s,z,a⟩
  inj' := by
    intro a c e
    cases e
    rfl

def rep (s : Kind) (z : Signs) : Index b → Action (M.G s z) :=
  Function.extend (tag b s z)
    (fun a ↦ Langlands.pull (fiber b s z).chart.symm.toMonoidHom ((fiber b s z).rep a))
    (fun _ ↦ GLUnitary.line 1)

def valid (s : Kind) (z : Signs) : Set (Index b) :=
  tag b s z '' (fiber b s z).valid

/-- Transfer the representatives along the chart and attach their signature. -/
theorem atlas_exists (s : Kind) (z : Signs) :
    ∃ A : Representatives (rep b s z) (valid b s z), ∀ X,
      X ∈ A.cw ↔ Langlands.pull (fiber b s z).chart.toMonoidHom X ∈ (fiber b s z).atlas.cw :=
  (fiber b s z).atlas.transport (fiber b s z).chart (tag b s z) (rep b s z)
    (fun a _ ↦ Representatives.extend_chart (fiber b s z).rep (fiber b s z).chart
      (tag b s z) (tag b s z).injective (fun _ ↦ GLUnitary.line 1) a)

/-- The same groups and oscillator. Only the enumeration of objects changes. -/
def full : Models where
  G := M.G
  A := Index b
  rep := rep b
  valid := valid b
  atlas s z := (atlas_exists b s z).choose
  pair := M.pair
  W := M.W

/-- All differential and central data are taken from the given real forms. -/
def catalog : Catalog D (full b) := fun s z h ↦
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

end BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
