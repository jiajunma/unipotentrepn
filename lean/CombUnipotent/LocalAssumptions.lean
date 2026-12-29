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
# The local ledger of external theorems

The sets specify the intended models. For example the Cartan formula
is asserted for the real groups in this scope, never for arbitrary
functions on arbitrary measure spaces. No global instance is provided.

Each field names a separate proposition. Use the accessors below in
applications. When a proof becomes available, delete the field and
replace the accessor's body. The applications retain their statements.
-/

namespace BMSZ
open Theory
open Analysis.SectionTen.InductionStep (Stage Smooth Theta CharacterLaw)
open Analysis.SectionTen.InductionStep.ClassicalGroup.Family (SiegelProblem)

structure LocalData where
  enveloping : ∀ (R : Type) [Ring R] [Algebra ℂ R], Prop := fun _ _ _ ↦ False
  unitarySystems : Set UnitaryFock.System := ∅
  unitaryLifts : Set UnitaryLift.Data := ∅
  unitaryPackets : Set UnitaryLift.Data := ∅
  splitModels : ∀ s n, Set (SplitVogan.System s n) := fun _ _ ↦ ∅
  towers : Set Tower := ∅
  cycleStages : Set Stage := ∅
  dualityModels : ∀ S : Stage, Set (BVDual.Datum S) := fun _ ↦ ∅
  orbitFrames : ∀ S, Set (OrbitFrame S) := fun _ ↦ ∅
  inductionFrames : ∀ S, Set (InductionFrame S) := fun _ ↦ ∅
  fullLifts : ∀ {S A : Stage} {x : ℕ} {X : Smooth A} (t : Theta S X x),
    Set (RowFrame t) := fun _ ↦ ∅
  groups : Set RealGroup := ∅
  restrictions : Set IndexTwo := ∅
  packets : Set Packet := ∅
  typeA : Set A.Problem := ∅
  linearFamilies : ∀ L : A.Linear, Set (GLUnitary.Family L) := fun _ ↦ ∅
  reductions : Set A.Reduction := ∅
  parabolics : Set ParabolicModel := ∅
  howePairs : Set GoodCoinvariant.Pair := ∅
  smoothCategories : Set GoodCoinvariant.Category := ∅
  weaklyFairModules : Set GoodUnitary.Fair.Derived := ∅
  characters : ∀ (G : Type) [Group G], Set (CharacterSpace G) := fun _ _ ↦ ∅
  traceModels : ∀ (M G : Type) [Group M] [Group G], Set (CharacterSpace.Parabolic M G) :=
    fun _ _ _ _ ↦ ∅
  siegel : Set SiegelProblem := ∅
  globalizations : Set Stage := ∅
  /-- Index set of the doubled groups for ordinary Howe and character registrations. -/
  principalGroups : Set Analysis.SectionTen.InductionStep.ClassicalGroup := ∅
  oscillatorTests : Set GoodIntegral.OscillatorChoice.Rallis.Problem := ∅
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

theorem LocalAssumptions.splitVogan {D : LocalData} {s n} (M : SplitX s n)
    (h : M ∈ D.splitCartans s n) : M.Vogan := by
  change M = SplitVogan.cartan s n at h
  subst M
  exact SplitVogan.injective s n

/-- Only external theorems. Recursion (3.16), cycle comparison, packet
membership and the combinatorial calculations are separate obligations. -/
class LocalAssumptions (D : LocalData) : Prop where
  duflo : ∀ (R : Type) [Ring R] [Algebra ℂ R], D.enveloping R → TypeAPacket.Duflo R
  barbaschVogan : ∀ {S} (d : BVDual.Datum S), d ∈ D.dualityModels S → d.Ordinary
  metaplecticDuality : ∀ {S} (d : BVDual.Datum S), d ∈ D.dualityModels S → d.Metaplectic
  unitaryTensors : ∀ M ∈ D.unitarySystems, M.Completions
  unitaryDuals : ∀ M ∈ D.unitarySystems, M.Separates
  unitaryJacobi : ∀ M ∈ D.unitarySystems, UnitaryFock.Covariant.JacobiModel M
  unitarySum : ∀ M ∈ D.unitarySystems, M.StandardSum
  unitaryOrigin : ∀ C ∈ D.unitaryLifts, C.Origin
  unitaryPrimitive : ∀ C ∈ D.unitaryLifts, C.PrimitiveInput
  unitaryFair : ∀ C ∈ D.unitaryLifts ∪ D.unitaryPackets, Nonempty (GoodUnitary.Fair.Models C)
  unitaryDuality : ∀ C ∈ D.unitaryLifts, C.Duality
  unitaryTheta : ∀ C ∈ D.unitaryLifts, C.Theta
  splitSeparation : ∀ {s n} (M : SplitVogan.System s n), M ∈ D.splitModels s n → M.Separates
  howeCW : ∀ T ∈ D.towers, T.HoweCW
  howeDuality : ∀ T ∈ D.towers, T.HoweDuality
  howeMultiplicity : ∀ T ∈ D.towers, T.HoweMultiplicity
  finiteLength : ∀ T ∈ D.towers, ∀ s z a, a ∈ T.cw s z →
    UnitaryLift.Series (T.rep s z) (T.cw s z) a
  characterAction : ∀ S ∈ D.cycleStages, CharacterLaw S
  primitive : ∀ {S} (u : OrbitFrame S), u ∈ D.orbitFrames S → u.PrimitiveTheory
  normalizedCenter : ∀ {S} (r : InductionFrame S), r ∈ D.inductionFrames S → r.CenterFormula
  inducedSupport : ∀ {S} (r : InductionFrame S), r ∈ D.inductionFrames S → r.SupportInduction
  przebinda : ∀ {S A : Stage} {x} {X : Smooth A} {t : Theta S X x} (r : RowFrame t),
    r ∈ D.fullLifts t → r.Transfer
  jointHowe : ∀ {S A : Stage} {x} {X : Smooth A} {t : Theta S X x} (r : RowFrame t),
    r ∈ D.fullLifts t → RowFrame.Quotients t
  cartan : ∀ R ∈ D.groups, R.CartanFormula
  jacobian : ∀ R ∈ D.groups, R.JacobianBound
  harishChandra : ∀ R ∈ D.groups, R.HarishChandra
  clifford : ∀ P ∈ D.restrictions, P.CliffordTheory
  regularCharacters : ∀ P ∈ D.packets, P.RegularCharacters
  familyOrder : ∀ P ∈ D.packets, P.FamilyOrder
  geometricCut : ∀ P ∈ D.packets, P.GeometricCut
  aTranslation : ∀ P ∈ D.typeA, A.Problem.OnModel A.Model.Translation P
  aFiltration : ∀ P ∈ D.typeA, A.Problem.OnModel A.Model.Filtration P
  aFamilies : ∀ P ∈ D.typeA, A.Problem.OnModel A.Model.FamiliesA P
  aCartans : ∀ P ∈ D.typeA, P.Cartans
  vogan : ∀ L : A.Linear, .linear L ∈ D.typeA → L.Vogan
  linearModels : ∀ {L : A.Linear} (F : GLUnitary.Family L),
    F ∈ D.linearFamilies L → F.Models
  topCells : ∀ {xs : DualPart} {hs : xs.SortedGE} {cv : Bool} {pq : Orbit.Signs}
    (P : A.Unitary hs cv pq), .unitary P ∈ D.typeA → TypeA.Good cv xs → P.TopCells
  lands : ∀ J ∈ D.reductions, J.Lands
  barbasch : ∀ J ∈ D.reductions, J.Barbasch
  schmidVilonen : ∀ J ∈ D.parabolics, J.SchmidVilonen
  wavefrontInduction : ∀ J ∈ D.parabolics, J.Barbasch
  howeBilinear : ∀ P ∈ D.howePairs, P.Howe
  howeClosure : ∀ P ∈ D.howePairs, P.Closed
  smoothFinite : ∀ C ∈ D.smoothCategories, C.FiniteLength
  weaklyFair : ∀ F ∈ D.weaklyFairModules, GoodUnitary.Fair.Vogan F
  characterIndependent : ∀ {G : Type} [Group G] (X : CharacterSpace G), X ∈ D.characters G →
    X.Independent
  characterAdditive : ∀ {G : Type} [Group G] (X : CharacterSpace G), X ∈ D.characters G →
    X.Additive
  normalizedTrace : ∀ {M G : Type} [Group M] [Group G] (p : CharacterSpace.Parabolic M G),
    p ∈ D.traceModels M G → p.Formula
  /-- Lemma 7.9(a)--(d) on the specified family of degenerate principal series. -/
  rallis : ∀ P ∈ D.siegel, P.Rallis
  /-- Smooth vectors of a given unitary globalization on this real group. -/
  smoothVectors : ∀ S ∈ D.globalizations, GoodSobolev.Globalization S
  /-- The compact test for one specified pair of covers. The positivity
  of the Haar quotient, its kernel and Lemma 7.9(e) are derived separately. -/
  oscillatorModel : ∀ P ∈ D.oscillatorTests, P.Model
  /-- Comparison on each specified character family, at bounded members. -/
  familySchmidVilonen : ∀ J ∈ D.characterFamilies, J.SchmidVilonen
  /-- The character formula only. The integral proof supplies boundedness. -/
  topWavefront : ∀ J ∈ D.topFamilies, WavefrontRow.WavefrontEquation J
  /-- Separate local character expansions on the Levi and the ambient group. -/
  asymptotics : ∀ R ∈ D.germs, R.Ordinary
  /-- Two local character limits in matched additive Haar measures.
  The frequency map and the dimension shift are fixed by the real flag. -/
  matchedLimits : ∀ R ∈ D.matchedModels, R.Matched
  /-- Distributional asymptotics before proving regularity on a compact window. -/
  expansions : ∀ R ∈ D.expansionModels, R.Expansions
  /-- Trace of a smoothing operator on one specified group. -/
  nuclearTrace : ∀ P ∈ D.nuclearModels, P.Valid
  /-- Separable expansion of a smooth kernel in the compact realization. -/
  kernelExpansion : ∀ P ∈ D.kernelProblems, P.Expanded
  /-- Locally integrable character and finite rank trace in a single representation. -/
  regularTrace : ∀ P ∈ D.regularModels, P.Valid

theorem LocalAssumptions.globalization {D : LocalData} [LocalAssumptions D]
    (S : Stage) (h : S ∈ D.globalizations) : GoodSobolev.Globalization S :=
  LocalAssumptions.smoothVectors S h

theorem LocalAssumptions.decomposition {D : LocalData} [LocalAssumptions D]
    (P : SiegelProblem) (h : P ∈ D.siegel) : P.factors.Decomposition :=
  LocalAssumptions.rallis P h

theorem LocalAssumptions.characterInput {D : LocalData} [LocalAssumptions D]
    (P : Packet) (h : P ∈ D.packets) : P.CharacterInput :=
  (LocalAssumptions.regularCharacters P h).characterInput

theorem LocalAssumptions.fullCellTheory {D : LocalData} [LocalAssumptions D]
    (P : Packet) (h : P ∈ D.packets) : P.FullCellTheory :=
  (LocalAssumptions.characterInput P h).fullCellTheory

theorem LocalAssumptions.standard {D : LocalData} [LocalAssumptions D]
    (P : Packet) (h : P ∈ D.packets) : P.matrixCartans.Standard :=
  (LocalAssumptions.characterInput P h).standard

theorem LocalAssumptions.cellTheory {D : LocalData} [LocalAssumptions D]
    (P : Packet) (h : P ∈ D.packets) : P.CellTheory :=
  (LocalAssumptions.fullCellTheory P h).cellTheory

theorem LocalAssumptions.translation {D : LocalData} [LocalAssumptions D]
    (P : Packet) (h : P ∈ D.packets) : P.Translation :=
  (LocalAssumptions.cellTheory P h).translation

theorem LocalAssumptions.filtration {D : LocalData} [LocalAssumptions D]
    (P : Packet) (h : P ∈ D.packets) : P.Filtration :=
  (LocalAssumptions.cellTheory P h).filtration

theorem LocalAssumptions.weakDuals {D : LocalData} [LocalAssumptions D]
    (P : Packet) (h : P ∈ D.packets) : P.WeakDuals :=
  (LocalAssumptions.cellTheory P h).weakDuals

theorem LocalAssumptions.unitaryFock {D : LocalData} [LocalAssumptions D]
    (M : UnitaryFock.System) (h : M ∈ D.unitarySystems) : M.StandardFock :=
  (LocalAssumptions.unitaryJacobi _ h).standard

theorem LocalAssumptions.unitaryStandard {D : LocalData} [LocalAssumptions D]
    (C : UnitaryLift.Data) (h : C ∈ D.unitaryLifts ∪ D.unitaryPackets) : C.StandardUnitarity :=
  (LocalAssumptions.unitaryFair _ h).elim fun M ↦ M.standard

theorem LocalAssumptions.unitaryClassical {D : LocalData} [LocalAssumptions D]
    (C : UnitaryLift.Data) (h : C ∈ D.unitaryLifts) : C.Classical :=
  ⟨LocalAssumptions.unitaryPrimitive _ h,LocalAssumptions.unitaryStandard _ (Or.inl h)⟩

theorem LocalAssumptions.cartanFrames {D : LocalData}
    (P : Packet) (_h : P ∈ D.packets) : P.matrixCartans.CartanFrames := P.matrix_frames

theorem LocalAssumptions.cartanRepresentatives {D : LocalData}
    (P : Packet) (_h : P ∈ D.packets) : P.matrixCartans.CartanRepresentatives :=
  P.matrix_representatives

theorem LocalAssumptions.cartanParameters {D : LocalData}
    (P : Packet) (_h : P ∈ D.packets) : P.matrixCartans.CartanParameters := P.matrix_parameters

namespace Theory
variable {D : LocalData} [LocalAssumptions D]

theorem characterLaw {S : Stage} (h : S ∈ D.cycleStages) : CharacterLaw S :=
  LocalAssumptions.characterAction S h

noncomputable def OrbitFrame.scopedCategory {S : Stage} (u : OrbitFrame S) (h : u ∈ D.orbitFrames S)
    (ho : DualPart.OrbitInput S.rows (Counting.root S.sig.kind)) (hw : u.Reads) :
    Analysis.SectionTen.InductionStep.Category S :=
  u.category (LocalAssumptions.primitive u h) ho hw

noncomputable def RowFrame.scopedTheory {S A : Stage} {x} {X : Smooth A} {t : Theta S X x}
    (r : RowFrame t) (hr : r ∈ D.fullLifts t) (hu : r.tests ∈ D.orbitFrames S)
    (ho : DualPart.OrbitInput S.rows (Counting.root S.sig.kind))
    (hw : r.tests.Reads) (hg : r.Filtered) : t.Theory :=
  r.theory (LocalAssumptions.primitive _ hu) ho hw (LocalAssumptions.przebinda r hr)
    hg (LocalAssumptions.jointHowe r hr)

theorem ParabolicModel.comparisons {J : ParabolicModel} (h : J ∈ D.parabolics) :
    J.SchmidVilonen ∧ J.Barbasch :=
  ⟨LocalAssumptions.schmidVilonen _ h, LocalAssumptions.wavefrontInduction _ h⟩

theorem UnitaryLift.Data.inputs {C : UnitaryLift.Data} (h : C ∈ D.unitaryLifts)
    (hM : C.M ∈ D.unitarySystems) : C.Inputs :=
  ⟨LocalAssumptions.unitaryTensors _ hM, LocalAssumptions.unitaryOrigin _ h,
    LocalAssumptions.unitaryClassical _ h, LocalAssumptions.unitaryDuality _ h,
    LocalAssumptions.unitaryTheta _ h⟩

theorem Tower.howeCW {T : Tower} (h : T ∈ D.towers) : T.HoweCW :=
  LocalAssumptions.howeCW T h

theorem Tower.howeDuality {T : Tower} (h : T ∈ D.towers) : T.HoweDuality :=
  LocalAssumptions.howeDuality T h

theorem Tower.howeMultiplicity {T : Tower} (h : T ∈ D.towers) : T.HoweMultiplicity :=
  LocalAssumptions.howeMultiplicity T h

theorem RealGroup.cartanFormula {R : RealGroup} (h : R ∈ D.groups) : R.CartanFormula :=
  LocalAssumptions.cartan R h

theorem RealGroup.jacobianBound {R : RealGroup} (h : R ∈ D.groups) : R.JacobianBound :=
  LocalAssumptions.jacobian R h

theorem RealGroup.harishChandra {R : RealGroup} (h : R ∈ D.groups) : R.HarishChandra :=
  LocalAssumptions.harishChandra R h

theorem IndexTwo.clifford {P : IndexTwo} (h : P ∈ D.restrictions) : P.CliffordTheory :=
  LocalAssumptions.clifford P h

namespace Packet
variable {P : Packet}

theorem translation (h : P ∈ D.packets) : P.Translation := LocalAssumptions.translation P h

theorem filtration (h : P ∈ D.packets) : P.Filtration := LocalAssumptions.filtration P h

theorem familyOrder (h : P ∈ D.packets) : P.FamilyOrder := LocalAssumptions.familyOrder P h

theorem weakDuals (h : P ∈ D.packets) : P.WeakDuals := LocalAssumptions.weakDuals P h

theorem geometricCut (h : P ∈ D.packets) : P.GeometricCut := LocalAssumptions.geometricCut P h

theorem standard (h : P ∈ D.packets) : P.matrixCartans.Standard := LocalAssumptions.standard P h

omit [LocalAssumptions D] in
theorem cartanParameters (h : P ∈ D.packets) : P.matrixCartans.CartanParameters :=
  LocalAssumptions.cartanParameters P h

omit [LocalAssumptions D] in
theorem cartanSources (h : P ∈ D.packets) : P.matrixCartans.CartanSources :=
  P.matrixCartans.sources_of_parameters (cartanParameters h)

omit [LocalAssumptions D] in
theorem cartanCharts (_h : P ∈ D.packets) : P.matrixCartans.CartanCharts := P.matrix_charts

/-- The equation for the number of irreducible classes is derived here. -/
theorem count_eq (h : P ∈ D.packets) :
    Nat.card P.U = Counting.count P.xs P.s P.z P.i :=
  reduce_with_matrices (translation h) (filtration h) (familyOrder h) (weakDuals h)
    (geometricCut h) (standard h)

theorem validated (h : P ∈ D.packets) :
    Counting.count? P.xs P.s P.z P.i = some (Nat.card P.U) := by
  rw [Counting.count?,ite_eq_left ⟨P.orbit,P.form⟩,count_eq h]

end Packet
end Theory

namespace UnitaryFock.System
variable {D : LocalData} [LocalAssumptions D] {M : System}

theorem three_box_test (h : M ∈ D.unitarySystems) :
    Subsingleton (M.rep painting.group (M.run false painting)).V ∧
    Nontrivial (M.rep painting.group (M.run true painting)).V ∧
    M.run true painting ≠ M.run false painting :=
  test_both (LocalAssumptions.unitaryTensors _ h) (LocalAssumptions.unitaryDuals _ h)
    (LocalAssumptions.unitaryFock _ h) (LocalAssumptions.unitarySum _ h)

end UnitaryFock.System
end BMSZ
