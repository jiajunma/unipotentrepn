import CombUnipotent.Theory.Howe
import CombUnipotent.Theory.GoodCoinvariantHowe
import CombUnipotent.Theory.DistributionCharacter
import CombUnipotent.Theory.CentralDuflo
import CombUnipotent.BVDual.Input
import CombUnipotent.Theory.InductionFrame
import CombUnipotent.Cartans.RealMatrixPacketCount
import CombUnipotent.Cartans.RealMatrixPacketRegularCharacters
import CombUnipotent.Theory.RealGroup
import CombUnipotent.Theory.IndexTwo
import CombUnipotent.Theory.PacketProof
import CombUnipotent.Theory.TypeAProof
import CombUnipotent.Theory.GeneralLinearUnitaryModels
import CombUnipotent.Theory.GoodUnitaryFairModels
import CombUnipotent.Theory.SplitVogan
import CombUnipotent.Theory.ParabolicComparison
import CombUnipotent.Theory.WavefrontGermScope
import CombUnipotent.Theory.WavefrontGermTraceScope
import CombUnipotent.Theory.WavefrontColumnModel
import CombUnipotent.Theory.WavefrontFourierMatched
import CombUnipotent.Fock.CovariantRealization
import CombUnipotent.Unitary.LiftInputs
import CombUnipotent.Unitary.Series
import CombUnipotent.Analysis.OpenCellRallisSequence
import CombUnipotent.Theory.GoodIntegralOscillatorProblem
import CombUnipotent.Theory.SmoothGlobalization
import CombUnipotent.Theory.GoodIntegralOscillatorCW
import CombUnipotent.Theory.SiegelLengthParameter

/-!
# Domains for model comparisons

Each set in `LocalData` selects objects, for example a packet with its
given parameter and orientation. There is no assertion about the selected
objects in this structure. The propositions below state separate inputs
for arguments that range over a family. Each quantifier displays both
the selected object and the assertion on that object. A caller must
supply the relevant proof, even when the set has just one member.
-/

namespace BMSZ
open Theory
open Analysis.SectionTen.InductionStep (Stage Smooth Theta CharacterLaw)
open Analysis.SectionTen.InductionStep.ClassicalGroup.Family (SiegelProblem)

structure LocalData where
  unitarySystems : Set UnitaryFock.System := ∅
  unitaryLifts : Set UnitaryLift.Data := ∅
  unitaryPackets : Set UnitaryLift.Data := ∅
  splitModels : ∀ s n, Set (SplitVogan.System s n) := fun _ _ ↦ ∅
  cycleStages : Set Stage := ∅
  dualityModels : ∀ S : Stage, Set (BVDual.Datum S) := fun _ ↦ ∅
  orbitFrames : ∀ S, Set (OrbitFrame S) := fun _ ↦ ∅
  inductionFrames : ∀ S, Set (InductionFrame S) := fun _ ↦ ∅
  /-- Indices for the chosen histories and oscillator models. Membership
  supplies no assertion about the two central actions. -/
  fullLifts : ∀ {S A : Stage} {x : ℕ} {X : Smooth A} (t : Theta S X x),
    Set (RowFrame t) := fun _ ↦ ∅
  restrictions : Set IndexTwo := ∅
  packets : Set Packet := ∅
  typeA : Set A.Problem := ∅
  linearFamilies : ∀ L : A.Linear, Set (GLUnitary.Family L) := fun _ ↦ ∅
  reductions : Set A.Reduction := ∅
  parabolics : Set ParabolicModel := ∅
  weaklyFairModules : Set GoodUnitary.Fair.Derived := ∅
  characters : ∀ (G : Type) [Group G], Set (CharacterSpace G) := fun _ _ ↦ ∅
  traceModels : ∀ (M G : Type) [Group M] [Group G], Set (CharacterSpace.Parabolic M G) :=
    fun _ _ _ _ ↦ ∅
  globalizations : Set Stage := ∅
  /-- Index set of the doubled groups for ordinary Howe and character registrations. -/
  principalGroups : Set Analysis.SectionTen.InductionStep.ClassicalGroup := ∅
  characterFamilies : Set ParabolicModel := ∅
  topFamilies : Set ParabolicModel := ∅
  germs : Set WavefrontRow.Incidence.Germs.ScopedCharacter := ∅
  matchedModels : Set WavefrontRow.Incidence.Germs.ScopedCharacter := ∅
  expansionModels : Set WavefrontRow.Incidence.Germs.ScopedCharacter := ∅
  nuclearModels : Set WavefrontRow.Incidence.Germs.NuclearModel := ∅
  kernelProblems : Set WavefrontRow.Incidence.Germs.KernelProblem := ∅
  regularModels : Set WavefrontRow.Incidence.Germs.Column.CharacterModel := ∅
  /-- Optional transition data. Length bounds on these rows are theorems. -/
  scalarSeries : Set SiegelProblem := ∅

/-- Only the actual continuous characters modulo the real Weyl group
are used to separate split parameters. -/
noncomputable def LocalData.splitCartans (_ : LocalData) (s : Analysis.Kind) (n : ℕ) :
    Set (SplitX s n) := {SplitVogan.cartan s n}

theorem LocalData.splitVogan {D : LocalData} {s n} (M : SplitX s n)
    (h : M ∈ D.splitCartans s n) : M.Vogan := by
  change M = SplitVogan.cartan s n at h
  subst M
  exact SplitVogan.injective s n

namespace LocalData

abbrev BarbaschVoganOn (D : LocalData) : Prop :=
  ∀ {S} (d : BVDual.Datum S), d ∈ D.dualityModels S → d.Ordinary

abbrev MetaplecticDualityOn (D : LocalData) : Prop :=
  ∀ {S} (d : BVDual.Datum S), d ∈ D.dualityModels S → d.Metaplectic

abbrev UnitaryTensorsOn (D : LocalData) : Prop :=
  ∀ M ∈ D.unitarySystems, M.Completions

abbrev UnitaryDualsOn (D : LocalData) : Prop :=
  ∀ M ∈ D.unitarySystems, M.Separates

abbrev UnitaryJacobiOn (D : LocalData) : Prop :=
  ∀ M ∈ D.unitarySystems, UnitaryFock.Covariant.JacobiModel M

abbrev UnitarySumOn (D : LocalData) : Prop :=
  ∀ M ∈ D.unitarySystems, M.StandardSum

abbrev UnitaryOriginOn (D : LocalData) : Prop :=
  ∀ C ∈ D.unitaryLifts, C.Origin

abbrev UnitaryPrimitiveOn (D : LocalData) : Prop :=
  ∀ C ∈ D.unitaryLifts, C.PrimitiveInput

abbrev UnitaryFairOn (D : LocalData) : Prop :=
  ∀ C ∈ D.unitaryLifts ∪ D.unitaryPackets, Nonempty (GoodUnitary.Fair.Models C)

abbrev UnitaryDualityOn (D : LocalData) : Prop :=
  ∀ C ∈ D.unitaryLifts, C.Duality

abbrev UnitaryThetaOn (D : LocalData) : Prop :=
  ∀ C ∈ D.unitaryLifts, C.Theta

abbrev SplitSeparationOn (D : LocalData) : Prop :=
  ∀ {s n} (M : SplitVogan.System s n), M ∈ D.splitModels s n → M.Separates

abbrev CharacterActionOn (D : LocalData) : Prop :=
  ∀ S ∈ D.cycleStages, CharacterLaw S

abbrev PrimitiveOn (D : LocalData) : Prop :=
  ∀ {S} (u : OrbitFrame S), u ∈ D.orbitFrames S → u.PrimitiveTheory

abbrev NormalizedCenterOn (D : LocalData) : Prop :=
  ∀ {S} (r : InductionFrame S), r ∈ D.inductionFrames S → r.CenterFormula

abbrev InducedSupportOn (D : LocalData) : Prop :=
  ∀ {S} (r : InductionFrame S), r ∈ D.inductionFrames S → r.SupportInduction

abbrev CliffordOn (D : LocalData) : Prop :=
  ∀ P ∈ D.restrictions, P.CliffordTheory

abbrev RegularCharactersOn (D : LocalData) : Prop :=
  ∀ P ∈ D.packets, P.RegularCharacters

abbrev FamilyOrderOn (D : LocalData) : Prop :=
  ∀ P ∈ D.packets, P.FamilyOrder

abbrev GeometricCutOn (D : LocalData) : Prop :=
  ∀ P ∈ D.packets, P.GeometricCut

abbrev ATranslationOn (D : LocalData) : Prop :=
  ∀ P ∈ D.typeA, A.Problem.OnModel A.Model.Translation P

abbrev AFiltrationOn (D : LocalData) : Prop :=
  ∀ P ∈ D.typeA, A.Problem.OnModel A.Model.Filtration P

abbrev AFamiliesOn (D : LocalData) : Prop :=
  ∀ P ∈ D.typeA, A.Problem.OnModel A.Model.FamiliesA P

abbrev ACartansOn (D : LocalData) : Prop :=
  ∀ P ∈ D.typeA, P.Cartans

abbrev VoganOn (D : LocalData) : Prop :=
  ∀ L : A.Linear, .linear L ∈ D.typeA → L.Vogan

abbrev LinearModelsOn (D : LocalData) : Prop :=
  ∀ {L : A.Linear} (F : GLUnitary.Family L),
    F ∈ D.linearFamilies L → F.Models

abbrev TopCellsOn (D : LocalData) : Prop :=
  ∀ {xs : DualPart} {hs : xs.SortedGE} {cv : Bool} {pq : Orbit.Signs}
    (P : A.Unitary hs cv pq), .unitary P ∈ D.typeA → TypeA.Good cv xs → P.TopCells

abbrev LandsOn (D : LocalData) : Prop :=
  ∀ J ∈ D.reductions, J.Lands

abbrev BarbaschOn (D : LocalData) : Prop :=
  ∀ J ∈ D.reductions, J.Barbasch

abbrev SchmidVilonenOn (D : LocalData) : Prop :=
  ∀ J ∈ D.parabolics, J.SchmidVilonen

abbrev WavefrontInductionOn (D : LocalData) : Prop :=
  ∀ J ∈ D.parabolics, J.Barbasch

abbrev WeaklyFairOn (D : LocalData) : Prop :=
  ∀ F ∈ D.weaklyFairModules, GoodUnitary.Fair.Vogan F

abbrev CharacterIndependentOn (D : LocalData) : Prop :=
  ∀ {G : Type} [Group G] (X : CharacterSpace G), X ∈ D.characters G →
    X.Independent

abbrev CharacterAdditiveOn (D : LocalData) : Prop :=
  ∀ {G : Type} [Group G] (X : CharacterSpace G), X ∈ D.characters G →
    X.Additive

abbrev NormalizedTraceOn (D : LocalData) : Prop :=
  ∀ {M G : Type} [Group M] [Group G] (p : CharacterSpace.Parabolic M G),
    p ∈ D.traceModels M G → p.Formula

abbrev SmoothVectorsOn (D : LocalData) : Prop :=
  ∀ S ∈ D.globalizations, GoodSobolev.Globalization S

abbrev FamilySchmidVilonenOn (D : LocalData) : Prop :=
  ∀ J ∈ D.characterFamilies, J.SchmidVilonen

abbrev TopWavefrontOn (D : LocalData) : Prop :=
  ∀ J ∈ D.topFamilies, WavefrontRow.WavefrontEquation J

abbrev AsymptoticsOn (D : LocalData) : Prop :=
  ∀ R ∈ D.germs, R.Ordinary

abbrev MatchedLimitsOn (D : LocalData) : Prop :=
  ∀ R ∈ D.matchedModels, R.Matched

abbrev ExpansionsOn (D : LocalData) : Prop :=
  ∀ R ∈ D.expansionModels, R.Expansions

abbrev NuclearTraceOn (D : LocalData) : Prop :=
  ∀ P ∈ D.nuclearModels, P.Valid

abbrev KernelExpansionOn (D : LocalData) : Prop :=
  ∀ P ∈ D.kernelProblems, P.Expanded

abbrev RegularTraceOn (D : LocalData) : Prop :=
  ∀ P ∈ D.regularModels, P.Valid

end LocalData

namespace Theory

theorem ParabolicModel.comparisons {D : LocalData}
    [hSV : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefront : Fact (LocalData.WavefrontInductionOn D)]
    {J : ParabolicModel} (h : J ∈ D.parabolics) : J.SchmidVilonen ∧ J.Barbasch :=
  ⟨hSV.out _ h, hWavefront.out _ h⟩

namespace UnitaryLift.Data

theorem standard_of_models {C : Data} (m : Nonempty (GoodUnitary.Fair.Models C)) :
    C.StandardUnitarity :=
  m.elim fun M ↦ M.standard

theorem classical_of_models {C : Data} (p : C.PrimitiveInput)
    (m : Nonempty (GoodUnitary.Fair.Models C)) : C.Classical :=
  ⟨p, standard_of_models m⟩

theorem inputs {D : LocalData}
    [tensors : Fact (LocalData.UnitaryTensorsOn D)]
    [origin : Fact (LocalData.UnitaryOriginOn D)]
    [primitive : Fact (LocalData.UnitaryPrimitiveOn D)]
    [fair : Fact (LocalData.UnitaryFairOn D)]
    [duality : Fact (LocalData.UnitaryDualityOn D)]
    [theta : Fact (LocalData.UnitaryThetaOn D)]
    {C : Data} (h : C ∈ D.unitaryLifts) (hM : C.M ∈ D.unitarySystems) : C.Inputs :=
  ⟨tensors.out _ hM, origin.out _ h,
    classical_of_models (primitive.out _ h) (fair.out _ (Or.inl h)),
    duality.out _ h, theta.out _ h⟩

end UnitaryLift.Data

namespace Packet
variable {P : Packet}

/-- The three inputs here concern just this connected packet. -/
theorem count_eq (hc : P.RegularCharacters) (ho : P.FamilyOrder) (hg : P.GeometricCut) :
    Nat.card P.U = Counting.count P.xs P.s P.z P.i :=
  let a := hc.characterInput
  let c := a.fullCellTheory.cellTheory
  reduce_with_matrices c.translation c.filtration ho c.weakDuals hg a.standard

theorem validated (hc : P.RegularCharacters) (ho : P.FamilyOrder) (hg : P.GeometricCut) :
    Counting.count? P.xs P.s P.z P.i = some (Nat.card P.U) := by
  rw [Counting.count?,ite_eq_left ⟨P.orbit,P.form⟩,count_eq hc ho hg]

end Packet
end Theory

namespace UnitaryFock.System

theorem three_box_test {M : System} (ht : M.Completions) (hd : M.Separates)
    (hj : Covariant.JacobiModel M) (hs : M.StandardSum) :
    Subsingleton (M.rep painting.group (M.run false painting)).V ∧
    Nontrivial (M.rep painting.group (M.run true painting)).V ∧
    M.run true painting ≠ M.run false painting :=
  test_both ht hd hj.standard hs

end UnitaryFock.System
end BMSZ
