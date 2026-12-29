import CombUnipotent.Theory.JAMSColumnIdentities
import CombUnipotent.Theory.JAMSColumnSkew

/-! # The prescribed complex Lie algebra in every adapted basis -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit

theorem coordinates_mem_lie {s : Signature} {b : BasisAt s} (hb : Adapted b) (A : Module.End ℂ
    (standardGroup s).V) :
    columnCoordinates b A ∈ skewAdjointMatricesLieSubalgebra ((family s.kind).gram s.dim) ↔ A ∈
      (standardGroup s).space.g := by
  have hgram : (gramAt b).toMatrix' = (family s.kind).gram s.dim :=
    (adapted_gram_iff b).mp hb
  rw [columnCoordinates_apply, ← hgram, column_skew_iff]
  constructor
  · intro h
    change ∀ x y, (standardGroup s).space.B (A x) y +
      (standardGroup s).space.B x (A y) = 0
    intro u v
    obtain ⟨x, hx⟩ := b.surjective u
    obtain ⟨y, hy⟩ := b.surjective v
    subst u
    subst v
    have hxy := h x y
    change (standardGroup s).space.B (b (columnOperator b A x)) (b y) +
      (standardGroup s).space.B (b x) (b (columnOperator b A y)) = 0 at hxy
    rw [columnOperator_eval b A x, columnOperator_eval b A y] at hxy
    exact hxy
  · intro h
    change ∀ x y, (standardGroup s).space.B (A x) y +
      (standardGroup s).space.B x (A y) = 0 at h
    intro x y
    change (standardGroup s).space.B (b (columnOperator b A x)) (b y) +
      (standardGroup s).space.B (b x) (b (columnOperator b A y)) = 0
    rw [columnOperator_eval b A x, columnOperator_eval b A y]
    exact h (b x) (b y)

end BMSZ.Theory.Paper.JAMS.Family
