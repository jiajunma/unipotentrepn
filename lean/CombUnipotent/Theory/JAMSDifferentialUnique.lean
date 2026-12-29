import CombUnipotent.Theory.JAMSDifferentialExt
import CombUnipotent.Theory.JAMSPacket

/-! # A single enveloping action in the special representation test -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Counting.ComplexGroups

theorem differential_unique {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {f : Family} {m : G →
    Mat n} {X : Action G} {d e : f.U n →ₐ[ℂ] Module.End ℂ X.V} [PolynormableSpace ℂ X.V] (hd :
    Differentiates m X d) (he : Differentiates m X e) (hs : spansLie f m) :
    d = e := by
  exact generator_ext_span hs (generator_on_directions hd he)

theorem specialA_iff_differential {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {X : Action G} {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X d) (hs :
    spansLie Family.linear m) (xs : DualPart) :
    SpecialA m xs X ↔ Valid .A n xs ∧ X.Simple ∧ TypeACW m X d ∧ Killed (linearValues xs) d := by
  constructor
  · rintro ⟨hvalid, hsimple, e, heCW, he, hk⟩
    letI : PolynormableSpace ℂ X.V := heCW.1
    have hde : d = e := generator_ext_span hs (generator_on_directions hd he)
    subst e
    exact ⟨hvalid, hsimple, heCW, hk⟩
  · rintro ⟨hvalid, hsimple, hCW, hk⟩
    exact ⟨hvalid, hsimple, d, hCW, hd, hk⟩

end BMSZ.Theory.Paper.JAMS.Family
