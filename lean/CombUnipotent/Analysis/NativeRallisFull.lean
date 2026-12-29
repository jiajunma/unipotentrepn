import CombUnipotent.Analysis.NativeAmbient
import CombUnipotent.Analysis.NativeTheta
import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryPair

/-!
# The scalar full lift in JAMS 7.9 and 7.10

The oscillator of the doubled group descends to the matrix group on the source.
We compare the *closed* spaces of differences, so the compact multiplicity
argument on the original oscillator applies to the quotient for this source.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Theory.WavefrontRow.Incidence
open Symplectic Heisenberg QuotientDual Sharp BMSZ.Analysis.SectionTen.Moment
open OscillatorChoice.Rallis
open OscillatorChoice.Rallis.OrdinaryPair (scalar unit unit_pure)
attribute [local instance] Two.model_poly polynormable_quotient StarExact.full_t2

/-- The trivial line is in the category for every cover. Genuineness is separate. -/
theorem scalar_cw {S : ClassicalGroup} (s : S.CoverData) : CasselmanWallach s (unitRep S) := by
  let D : Differential (S.native.paths s.finite) (unitRep S) :=
    { atLine := fun _ ↦ 0
      deriv := fun _ x L ↦ by
        change HasDerivAt (fun _ : ℝ ↦ L x) (L 0) 0
        rw [map_zero]
        exact hasDerivAt_const _ _ }
  refine ⟨⟨inferInstance, inferInstance, inferInstance, ?_, unit_continuous S,
    fun _ _ x L ↦ by
      change ContDiff ℝ _ (fun _ : ℝ ↦ L x)
      exact contDiff_const, ?_⟩, D, ⟨?_, ?_, ?_⟩⟩
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  · intro p hp
    exact ⟨0, p, hp, fun _ x ↦ by simp [unitRep]⟩
  · exact ⟨le_rfl, fun _ _ hx ↦ hx, fun _ _ _ ↦ Submodule.zero_mem _⟩
  · exact InvImage.wf Subtype.val (wellFounded_gt (α := Submodule ℂ ℂ))
  · exact InvImage.wf Subtype.val (wellFounded_lt (α := Submodule ℂ ℂ))

namespace Diagram

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)

/-- The ordinary pair with source [s], including the cover descent in type M. -/
def scalarPair : SchrödingerPair R S.linearPart :=
  ⟨p.large, S.linear_cover, d.linear_dual, n, d.linearOscillator p,
    d.linear_model p, d.linear_normalized p⟩

theorem scalar_relations :
    relations (Symplectic.source (d.linearOscillator p)) =
      relations (Symplectic.source d.ambient) := by
  unfold relations
  congr 2
  ext x
  constructor
  · rintro ⟨h, u, rfl⟩
    obtain ⟨g, rfl⟩ := S.native.cover.onto h
    exact ⟨g, u, congrArg (· - u) (d.linear_op p 1 g u).symm⟩
  rintro ⟨g, u, rfl⟩
  exact ⟨S.native.cover.proj g, u, congrArg (· - u) (d.linear_op p 1 g u)⟩

/-- The same target action on the original quotient realizes (3.16) for [s]. -/
theorem scalar_coinvariants :
    (d.scalarPair p).howePair.W.Coinvariants (Germs.action (residual d.ambient)) := by
  let N := relations (Symplectic.source d.ambient)
  refine ⟨N.mkQL, N.mkQ_surjective, N.isOpenMap_mkQ,
    N.ker_mkQ.trans ((d.scalar_relations p).symm.trans
      (GoodCoinvariant.relations (d.scalarPair p).howePair.W)), ?_⟩
  intro g x
  exact congrArg N.mkQ (show ((d.linearOscillator p).atPoint (g,1)).op x =
    (d.ambient.atPoint (g,1)).op x by
      simpa only [map_one] using d.linear_op p g 1 x)

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

/-- Only closure under the ordinary full lift is used here. -/
theorem scalar_casselmanWallach (h : (d.scalarPair p).HoweClosure) :
    CasselmanWallach p.large (residual d.ambient) := by
  exact h (scalar S.linearPart) (scalar_cw S.linear_cover) (d.scalarPair p).howePair.W
    ⟨unit (Model n), OrdinaryPair.tensor_equivariant (d.scalarPair p).standard⟩
    (Germs.action (residual d.ambient)) (d.scalar_coinvariants p)

theorem scalar_admissible {D : LocalData} [LocalAssumptions D]
    (hd : (d.scalarPair p).howePair ∈ D.howePairs) :
    Admissible R.dk R.native.K.subtype (residual d.ambient) :=
  (d.scalar_casselmanWallach p (LocalAssumptions.howeClosure _ hd)).admissible

end Diagram
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
