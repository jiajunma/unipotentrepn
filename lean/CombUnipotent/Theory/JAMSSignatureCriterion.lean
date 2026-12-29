import CombUnipotent.Theory.JAMSClassicalCriterion
import CombUnipotent.Theory.JAMSSignatureSizes

/-! # The invariant character and the annihilator for the six actual signatures -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit DualPart
open BMSZ.Theory

theorem signature_cyclic_ideal {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    (family s.kind).verma s.dim (Neutral.values xs) ≠ ⊤ ∧ onGenerator ((family s.kind).verma
      s.dim (Neutral.values xs)) (classicalChar (family s.kind) s.dim (Neutral.values xs)) := by
  have hc := signature_classicalSize s
  have hl := classical_parameter_length ho hd
  exact ⟨classical_verma_proper hc hl, classical_character_on hc hl⟩

theorem signature_kernel_character {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    (family s.kind).kernel s.dim (Neutral.values xs) = fixedKernel (classicalChar (family
      s.kind) s.dim (Neutral.values xs)) := by
  exact classical_kernel_character (signature_classicalSize s) (classical_parameter_length ho hd)

theorem signature_greatest {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    ∃ M : TwoSidedIdeal ((family s.kind).U s.dim), IsGreatest {I | Over (Neutral.values xs) I} M
      ∧ IsGreatest {I | OverFixed (classicalChar (family s.kind) s.dim (Neutral.values xs)) I} M
      := by
  exact classical_greatest (signature_classicalSize s) (classical_parameter_length ho hd)

theorem signature_annihilator_iff {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type} [AddCommGroup V] [Module
    ℂ V] [Nontrivial V] (d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V) :
    Killed (Neutral.values xs) d ↔ IsGreatest {I | OverFixed (classicalChar (family s.kind)
      s.dim (Neutral.values xs)) I} (stablePart (Annihilator.ideal d)) := by
  exact classical_annihilator_iff (signature_classicalSize s) (classical_parameter_length ho hd) d

theorem signature_character_action {s : Signature} {xs : DualPart} (ho : DualOrbit xs
    (Counting.root s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type}
    [AddCommGroup V] [Module ℂ V] [Nontrivial V] (d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V)
    (h : Killed (Neutral.values xs) d) (z : Subalgebra.center ℂ ((family s.kind).U s.dim)) (hz :
    z.val ∈ (family s.kind).invariants s.dim) :
    d z.val = algebraMap ℂ (Module.End ℂ V) ((classicalChar (family s.kind) s.dim
      (Neutral.values xs)) z) := by
  have hg := (classical_annihilator_iff (signature_classicalSize s) (classical_parameter_length ho hd) d).mp h
  exact fixed_character_action (classicalChar (family s.kind) s.dim (Neutral.values xs)) d hg.1 z hz

end BMSZ.Theory.Paper.JAMS.Family
