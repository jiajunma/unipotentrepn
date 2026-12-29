import CombUnipotent.Theory.JAMSBasisTransition
import CombUnipotent.Theory.JAMSConjugatedPath

/-! # Carrying a differentiated action and its entire annihilator to the new basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit

theorem change_adapted_action {s : Signature} {b c : BasisAt s} (hb : Adapted b) (hc : Adapted c)
    {X : Action (standardGroup s).G} {l : List ℤ} {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ
    X.V} (hd : Differentiates (classicalMatrix b) X d) (hk : Killed l d) :
    ∃ d' : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V, Differentiates (classicalMatrix c) X
      d' ∧ Killed l d' := by
  let u := basisTransition hb hc
  refine ⟨d.comp ((family s.kind).fullAction s.dim u).toAlgHom, ?_, ?_⟩
  · exact transport_differential (m := classicalMatrix b) (m₁ := classicalMatrix c)
      u (fun g ↦ classicalMatrix_change b c g) hd
  · exact killed_precompose u hk

end BMSZ.Theory.Paper.JAMS.Family
