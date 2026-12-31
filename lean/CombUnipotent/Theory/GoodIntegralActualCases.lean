import CombUnipotent.Theory.MixedIntegralExterior

/-! # The measured realization on every parameter of the counting theorem -/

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

open GoodSiegel _root_.ACResult
open MixedParameter (Key)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (F : Choices (forms b).stages)
    [hCharacterAction : Fact (LocalData.CharacterActionOn (scope b hAtlas t h F))]
  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h F))]
  [hClifford : Fact (LocalData.CliffordOn (scope b hAtlas t h F))]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn (scope b hAtlas t h F))]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn (scope b hAtlas t h F))]
  [hGeometricCut : Fact (LocalData.GeometricCutOn (scope b hAtlas t h F))]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn (scope b hAtlas t h F))]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn (scope b hAtlas t h F))]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h F))]
    (e : Assembly b hAtlas t h F)

/-- The data required at one dual orbit. An excluded signature has no
inducing flag and needs only its boundary evaluation. -/
inductive ParameterData : {xs : DualPart} → {s : Kind} → DualOrbit xs (root s) → Signs → Type 1 where
  | good (k : Parameter) (w : (forms b).Wall (registered b hAtlas) k) :
      ParameterData k.orbit.dualOrbit k.z
  | mixed (k : Key) (d : MixedRows.Input (e.fixed b hAtlas t h F).siegel k) : ParameterData k.orbit k.z
  | outside (k : Key) (f : Key → Bool) (hn : ¬Fits k.xs k.s k.z)
      (d : MixedRows.Exterior b hAtlas k t h F f) : ParameterData k.orbit k.z

namespace ParameterData
variable {b hAtlas t h F e} {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}
  (a : ParameterData b hAtlas t h F e q z)

def row : GoodSiegel.Row (e.fixed b hAtlas t h F).siegel q z := by
  cases a with
  | good k w => exact .good k (GoodRows.out_wall b hAtlas t h F k w)
  | mixed _ d => exact d.row
  | outside k f hn d =>
    exact .outside k (f := f) hn (fun he ↦ (MixedRows.not_exceptional k hn he).elim) d

def Realizes : Pieri.Indices q z .I × Fin (twists (Counting.good xs s) s) →
    Action (M.G s z) → Prop := by
  cases a with
  | good k _ => exact GoodRows.Realizes (e.fixed b hAtlas t h F).siegel k
  | mixed _ d => exact d.Realizes
  | outside _ _ _ _ => exact fun _ _ ↦ False

set_option maxHeartbeats 1500000 in
theorem realizes_iff (i : Pieri.Indices q z .I × Fin (twists (Counting.good xs s) s))
    (Y : Action (M.G s z)) :
    a.Realizes i Y ↔ IntegralAt a.row (e.fixed b hAtlas t h F).siegel.parabolic.registered.plan
      (fromPieri q z i) Y := by
  cases a with
  | good k w => exact GoodRows.realizes_iff _ k (GoodRows.out_wall b hAtlas t h F k w) i Y
  | mixed _ d => exact d.realizes_iff i Y
  | outside _ _ _ _ => exact Iff.rfl

end ParameterData

end BMSZ.Theory.GoodIntegral.Actual
