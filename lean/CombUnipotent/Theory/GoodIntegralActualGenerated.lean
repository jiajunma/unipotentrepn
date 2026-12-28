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

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (f : FrameChoices b t h F) (c : CharacterCycles b t h F)

variable [LocalAssumptions (selected b t h F f c)]

include f c

set_option maxHeartbeats 1000000 in
/-- At an arbitrary doubled row only the existence of its strict
predecessor is needed to access the chosen family of comparisons. -/
theorem selected_inputs (i : Index (forms b).stages) :
    InducedInputs (base b t h F i) (F i).u := by
  intro g
  let z : Available b t h F := ⟨i,g⟩
  let v := selected_matrix b t h F f c z
  let d := familyAt b t h F c z v
  let L := (forms b).stages
  let Q := i.p.program (L.labels i.p) (L.labels i.p.tail) i.hd
  refine ⟨g.choose,g.choose_spec,fun ψ hψ ↦ ?_⟩
  let j : NaturalAt b t h F z := ⟨ψ,hψ⟩
  let m := base b t h F i
  have a := prior_reading (k := (F i).k) m ((forms b).covers i.p.tail)
    g.choose_spec ((forms b).cycles i.p.tail)
  have r := selected_character b t h F f c z v
  exact ⟨d.Y j,chosen_vector m (F i).u g j,
    d.registered m.Z (F i).u a j Q.member Q.setup r (v j)⟩

/-- The matrix and wavefront hypotheses only involve the generated
lists. The compact endpoint is handled by its own local input. -/
theorem Comparisons.of_selected
    (x : ∀ i, SiegelRegistered.endpoint (F i).problem →
      Nonempty (SiegelFourier.HC (F i).problem)) : Comparisons b t h F :=
  ⟨x,selected_inputs b t h F f c⟩

end BMSZ.Theory.GoodIntegral.Actual
