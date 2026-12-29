import CombUnipotent.Analysis.NativeRallisLength
import CombUnipotent.Analysis.NativeRallisFull
import CombUnipotent.Analysis.NativeRallisPlane

/-!
# Lemma 7.9(e) for the actual scalar Howe pair

The only representation-theoretic hypotheses here are closure of the smooth
category under full theta lifting and the bilinear Howe theorem on that category.
They concern the matrix source, including when the middle group is metaplectic.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open Theory Theory.GoodIntegral Theory.WavefrontRow.Incidence
open Symplectic Symplectic.Two Heisenberg QuotientDual Sharp BMSZ.Analysis.SectionTen.Moment
open OscillatorChoice.Rallis
open OscillatorChoice.Rallis.OrdinaryPair (scalar unit scalar_simple)
attribute [local instance] Two.model_poly polynormable_quotient StarExact.full_smul
  StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open dk_inv

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable {S A U R : ClassicalGroup} {l m n k κ : ℕ}
  (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)
  (h : Appears S.sig A.sig U.sig k κ)

def scalar_projection :
    (d.scalarPair p).howePair.Projection (scalar S.linearPart)
      (Germs.action (residual d.ambient)) := by
  let t := GoodCoinvariant.product (d.scalar_coinvariants p)
  let q := t.choose
  obtain ⟨hq,he⟩ := t.choose_spec
  exact ⟨q.comp (unit (Model n)).toContinuousLinearMap,hq.comp (unit (Model n)).surjective,
    fun g a z x ↦ (congrArg q (OrdinaryPair.tensor_equivariant
      (d.scalarPair p).standard g a z x)).trans (he _ _ _)⟩

theorem scalar_finiteHowe (hc : (d.scalarPair p).HoweClosure)
    (hb : (d.scalarPair p).howePair.Howe) : FiniteHowe d.ambient := by
  have cw := d.scalar_casselmanWallach p hc
  obtain ⟨D,hD⟩ := cw.length
  have := cw.poly
  have := cw.separated
  have := cw.count
  refine ⟨cw.chains.1,hD.countable.irreducible cw.complete,?_⟩
  exact OrdinaryPair.unique (d.scalar_projection p) hb (scalar_cw S.linear_cover)
    (scalar_simple S.linearPart) (smooth_simple_quotients p.large) cw

include p h in
theorem scalar_nonzero :
    (relations (Symplectic.source d.ambient)).mkQ (SiegelVacuum.vector n) ≠ 0 := by
  intro he
  apply SiegelVacuum.detects d h (OscillatorChoice.phases p)
  exact SiegelVacuum.relations_le d h ((Submodule.Quotient.mk_eq_zero _).mp he)

include h in
/-- Every upper and lower summand is nonzero, irreducible and unitarizable. -/
theorem lemma_7_9_e (hc : (d.scalarPair p).HoweClosure)
    (hb : (d.scalarPair p).howePair.Howe) :
    (Germs.action (residual d.ambient)).Simple ∧
      Positive.UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) := by
  let D := Classical.choice (d.rallis_plane h)
  have hu := Orbital.haar_unitary h (OscillatorChoice.phases p) D
    (d.scalar_casselmanWallach p hc).admissible
  exact ⟨⟨⟨_,_,d.scalar_nonzero p h⟩,OscillatorChoice.Rallis.simple
    d.ambient (d.scalar_finiteHowe p hc hb) hu⟩,hu⟩

include h in
theorem scalar_irreducible {L : LocalData} [LocalAssumptions L]
    (hd : (d.scalarPair p).howePair ∈ L.howePairs) :
    Positive.Irreducible (trivialFull d.ambient) :=
  (d.lemma_7_9_e p h (LocalAssumptions.howeClosure _ hd)
    (LocalAssumptions.howeBilinear _ hd)).1.2

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
