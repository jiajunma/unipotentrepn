import CombUnipotent.Analysis.ThetaScalarLift
import CombUnipotent.Analysis.NativeRallisLength
import CombUnipotent.Analysis.NativeRallisFull
import CombUnipotent.Analysis.NativeRallisPlane

/-!
# Lemma 7.9(e) for the actual scalar Howe pair

The vacuum argument applies to the descended matrix source, including
the metaplectic case. The ordinary Howe implication without a
specified integral parameter is retained separately.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open Theory Theory.GoodIntegral Theory.WavefrontRow.Incidence
open Symplectic Symplectic.Two Heisenberg QuotientDual Sharp BMSZ.Analysis.SectionTen.Moment
open OscillatorChoice.Rallis
open OscillatorChoice.Rallis.OrdinaryPair (scalar unit scalar_simple)
attribute [local instance] Two.model_poly polynormable_quotient first_quotient StarExact.full_smul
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

theorem scalar_finiteHowe
    (hb : (d.scalarPair p).howePair.Howe) : FiniteHowe d.ambient := by
  have cw := d.scalar_casselmanWallach p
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

include p h
/-- Every upper and lower summand is nonzero, irreducible and unitarizable. -/
theorem lemma_7_9_e :
    (Germs.action (residual d.ambient)).Simple ∧
      Positive.UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) := by
  let D := Classical.choice (d.rallis_plane h)
  have hu := Orbital.haar_unitary h (OscillatorChoice.phases p) D
    (d.scalar_casselmanWallach p).admissible
  let N := relations (Symplectic.source d.ambient)
  let : UniformSpace (Space d.ambient) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space d.ambient) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space d.ambient) := OscillatorChoice.Rallis.complete d.ambient
  have hn := d.scalar_nonzero p h
  rw [SiegelVacuum.vector_eq] at hn
  refine ⟨⟨⟨_,_,hn⟩,(d.scalarPair p).vacuum_irreducible (π := residual d.ambient)
    N.mkQL N.mkQ_surjective ?_ ?_ hn hu⟩,hu⟩
  · intro g x
    exact congrArg N.mkQ (show ((d.linearOscillator p).atPoint (g,1)).op x =
      (d.ambient.atPoint (g,1)).op x by
        simpa only [map_one] using d.linear_op p g 1 x)
  intro g
  refine ⟨1,fun x ↦ ?_⟩
  rw [one_smul]
  apply (Submodule.Quotient.eq N).mpr
  unfold N
  rw [← d.scalar_relations p]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,x,rfl⟩)

theorem scalar_irreducible :
    Positive.Irreducible (trivialFull d.ambient) :=
  (d.lemma_7_9_e p h).1.2

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
