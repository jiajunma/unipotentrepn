import CombUnipotent.Theory.JAMSFormScalar
import CombUnipotent.Theory.JAMSSignatureSizes

/-! # The quadratic scalar of every classical special action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup BMSZ.Theory BMSZ.Theory.UnitaryLift
open BMSZ.Orbit DualPart

theorem classical_quadratic_scalar {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type}
    [AddCommGroup V] [Module ℂ V] {d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V} (hk : Killed
    (Neutral.values xs) d) (v : V) :
    d (formQuadratic (signature_classicalSize s)) v = formScalar (family s.kind) s.dim
      (Neutral.values xs) • v := by
  have hc := signature_classicalSize s
  have hz := form_quadratic_kernel hc (classical_parameter_length ho hd)
  exact form_scalar_from_kernel hc _ hz hk v

theorem form_quadratic_scalar {f : Family} {n : ℕ} (hc : classicalSize f n) {l : List ℤ} (hl :
    l.length = n / 2) {V : Type} [AddCommGroup V] [Module ℂ V] {d : f.U n →ₐ[ℂ] Module.End ℂ V} (hd
    : Killed l d) (v : V) :
    d (formQuadratic hc) v = formScalar f n l • v := by
  exact form_scalar_from_kernel hc (formScalar f n l) (form_quadratic_kernel hc hl) hd v

theorem special_classical_quadratic {s : Signature} {xs : DualPart} {X : Action (standardGroup
    s).G} (h : SpecialClassical s xs X) :
    ∃ (b : BasisAt s) (d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ X.V), Adapted b ∧
      Differentiates (classicalMatrix b) X d ∧ Killed (Neutral.values xs) d ∧ ∀ v, d
      (formQuadratic (signature_classicalSize s)) v = formScalar (family s.kind) s.dim
      (Neutral.values xs) • v := by
  obtain ⟨ho, hd, _, _, _, b, d, hb, ht, hk⟩ := h
  have hc := signature_classicalSize s
  have hz := form_quadratic_kernel hc (classical_parameter_length ho hd)
  exact ⟨b, d, hb, ht, hk, fun v ↦ form_scalar_from_kernel hc _ hz hk v⟩

end BMSZ.Theory.Paper.JAMS.Family
