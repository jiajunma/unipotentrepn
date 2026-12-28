import CombUnipotent.Theory.ParabolicTraceRegular
import CombUnipotent.Theory.WavefrontColumnTestBlend

/-! # The normalized character identity on the full matrix-group test space -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

open Column

/-- This describes only the target group and its test space, independently
of the parabolic or the two representations. -/
structure MatrixTests (D : CharacterSpace G) where
  V : Type
  [add : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [complete : CompleteSpace V]
  A : Type
  [ring : NormedRing A]
  [alg : NormedAlgebra ℝ A]
  [completeA : CompleteSpace A]
  B : G →* A
  cont : Continuous B
  u : V → G
  prod : Extension.Product {d | Direction d} u
  chart : Extension.MatrixFrame B u
  test : D.test = testFunctions G

omit [MeasurableSpace G] in
theorem MatrixTests.member {D : CharacterSpace G} (u : MatrixTests D) (f : D.test) :
    HasCompactSupport f.val ∧ Jets f.val := by
  change f.val ∈ testFunctions G
  exact u.test ▸ f.prop

variable [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G]

theorem MatrixTests.convention (c : Chart p) (m : MatrixTests p.target) :
    TestConvention c.dk p.target := by
  let _ := m.add
  let _ := m.space
  let _ := m.complete
  let _ := m.ring
  let _ := m.alg
  let _ := m.completeA
  let _ := c.compact
  let _ := c.toMeasures.haarK
  let : SecondCountableTopology p.K := inferInstanceAs (SecondCountableTopology (p.K : Set G))
  refine ⟨fun f ↦ Jets.inverse m.prod m.chart m.cont (m.member f).2,fun f _ hκ _ ↦ ?_⟩
  have h : testFunctions G ≤ p.target.test := le_of_eq m.test.symm
  apply h
  exact blend_member m.prod m.chart m.cont c.dk (m.member f) hκ

/-- Only single-group character statements will be supplied for these objects. -/
def Chart.characters (c : Chart p) : Set CharacterModel :=
  {Q | ∃ X Y, (X,Y) ∈ p.models ∧ (Q = c.sourceModel X ∨ Q = c.targetModel Y)}

variable [T2Space G] [LocallyCompactSpace G] [IsTopologicalGroup M] [T2Space M]
  [BorelSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]

theorem Chart.formula (c : Chart p) (m : MatrixTests p.target)
    (models : ∀ X Y, (X,Y) ∈ p.models → SmoothPair c X Y)
    (h : ∀ Q ∈ c.characters, Q.Valid) : p.Formula := by
  intro X Y r
  exact (models X Y r).regular (fun f ↦ (m.member f).2.continuous)
    (fun f ↦ (m.member f).1) (m.convention c)
    (h _ ⟨X,Y,r,.inl rfl⟩) (h _ ⟨X,Y,r,.inr rfl⟩)

end BMSZ.Theory.CharacterSpace.Parabolic
