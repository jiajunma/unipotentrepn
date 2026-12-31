import CombUnipotent.Theory.GoodIntegralActualMatrices

/-! # The fixed integral models with precisely the selected geometric inputs -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (f : FrameChoices b hAtlas t h F) (c : CharacterCycles b hAtlas t h F)

variable [hInducedSupport : Fact (LocalData.InducedSupportOn (selected b hAtlas t h F f c))]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn (selected b hAtlas t h F f c))]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn (selected b hAtlas t h F f c))]

include f c

set_option maxHeartbeats 1000000 in
/-- At an arbitrary doubled row only the existence of its strict
predecessor is needed to access the chosen family of comparisons. -/
theorem selected_inputs (i : Index (forms b).stages) :
    InducedInputs (base b hAtlas t h F i) (F i).u := by
  intro g
  let z : Available b hAtlas t h F := ⟨i,g⟩
  let v := selected_matrix b hAtlas t h F f c z
  let d := familyAt b hAtlas t h F c z v
  let L := (forms b).stages
  let Q := i.p.program (L.labels i.p) (L.labels i.p.tail) i.hd
  refine ⟨g.choose,g.choose_spec,fun ψ hψ ↦ ?_⟩
  let j : NaturalAt b hAtlas t h F z := ⟨ψ,hψ⟩
  let m := base b hAtlas t h F i
  have a := prior_reading (k := (F i).k) m ((forms b).covers i.p.tail)
    g.choose_spec ((forms b).cycles i.p.tail)
  have r := selected_character b hAtlas t h F f c z v
  exact ⟨d.Y j,chosen_vector m (F i).u g j,
    d.registered m.Z (F i).u a j Q.member Q.setup r (v j)⟩

/-- The matrix and wavefront hypotheses only involve the generated
lists. The native decomposition covers the endpoint as well. -/
theorem Comparisons.of_selected : Comparisons b hAtlas t h F :=
  ⟨selected_inputs b hAtlas t h F f c⟩

end BMSZ.Theory.GoodIntegral.Actual
