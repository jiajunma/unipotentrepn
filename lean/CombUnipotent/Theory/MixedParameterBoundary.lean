import CombUnipotent.Theory.MixedParameterEvaluation

/-! # The exterior of the signature inequalities -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {k : Key} {U : Type}

/-- On an orthogonal group evaluate on the actual restriction
summands. In positive very even type D use only the first orbit. -/
def Boundary (D : LocalData) [hClifford : Fact (LocalData.CliffordOn D)] (k : Key) (U : Type) : Prop :=
  if TwoOrbits k.xs k.s then
    ∃ (s : Sheet D U) (d : s.system.Oriented), Evaluated D k {y // d.first y} .I
  else if twists k.xs k.s = 1 then Evaluated D k U .I
  else ∃ s : Sheet D U, Evaluated D k s.sub .I

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem Boundary.whole (t : Boundary D k U) : Whole D U k.xs k.s k.z := by
  unfold Boundary at t
  unfold Whole Full
  split
  · rename_i h
    rw [ite_eq_left h] at t
    obtain ⟨s,d,e⟩ := t
    exact ⟨s,d,e.connected⟩
  rename_i h
  rw [ite_eq_right h] at t
  split
  · rename_i hs
    rw [ite_eq_left hs] at t
    exact t.connected
  rename_i hs
  rw [ite_eq_right hs] at t
  obtain ⟨s,e⟩ := t
  exact ⟨s.model,s.member,⟨s.identify⟩,e.connected⟩

theorem Boundary.missing (t : Boundary D k U) (hn : ¬Fits k.xs k.s k.z) :
    IsEmpty U ∧ Construction.count? k.xs k.s k.z = some 0 :=
  t.whole.missing hn

variable {M : Models} (b : Catalog D M) (r : M.Registered) (f : Key → Bool)

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem outside_evaluation (hn : ¬Fits k.xs k.s k.z)
    (t : Boundary (scope b r) k ((charts b r f).Unip k.xs k.s k.z)) :
    ParabolicInput (scope b r) (charts b r f) k.orbit k.z :=
  outside b r f k hn t.whole

end BMSZ.Theory.MixedParameter
