import CombUnipotent.Theory.GoodIntegralActualRebaseChart

/-! # Joint estimates and cycle readings on the prescribed flags -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  [hCharacterAction : Fact (LocalData.CharacterActionOn (scope b hAtlas t h F))]
  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h F))]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn (scope b hAtlas t h F))]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn (scope b hAtlas t h F))]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h F))]
  (e : Assembly b hAtlas t h F)

def Assembly.chart (i : Index (forms b).stages) :=
  let m := base b hAtlas t h F i
  let u := (F i).u
  on_registry (forms b) (scope b hAtlas t h F) (registered b hAtlas) (lie b t) (registered b hAtlas)
    (groups b t h) (e.fixed b hAtlas t h F) i.p i.hd
    (Compared.fixed_chart m u
      (fixed_cells m u) (e.once i) (fun p ↦ (forms b).covers p))

/-- For the exact flags specified by the compact models, the same
chart is used in the integral estimate and in the marked reading. -/
def Assembly.Measured : Prop :=
  let d := (e.fixed b hAtlas t h F).siegel
  let L := d.parabolic.registered.plan
  MeasuredSteps L ∧
  ∀ i : Index (forms b).stages,
    MeasuredFlag L i (F i) ∧
    d.OnChart i.p i.hd (e.chart b hAtlas t h F i) ∧
    ReadingsAt (base b hAtlas t h F i) (F i).u (L.rep i.p.tail)

theorem Assembly.measured : e.Measured b hAtlas t h F := by
  let d := (e.fixed b hAtlas t h F).siegel
  let L := d.parabolic.registered.plan
  refine ⟨measured_steps L,fun i ↦ ⟨measured_flag L i (F i),d.on_chart i.p i.hd _,?_⟩⟩
  let m := base b hAtlas t h F i
  let u := (F i).u
  apply FixedCells.readings m u (fixed_cells m u) (e.once i) (fun p ↦ (forms b).covers p)
    ((forms b).cycles i.p.tail)
  exact on_registry_history (forms b) (scope b hAtlas t h F) (registered b hAtlas) (lie b t)
    (registered b hAtlas) (e.fixed b hAtlas t h F) i.p.tail

end BMSZ.Theory.GoodIntegral.Actual
