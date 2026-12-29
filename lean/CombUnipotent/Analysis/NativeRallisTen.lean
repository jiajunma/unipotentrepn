import CombUnipotent.Analysis.NativeRallisPaired
import CombUnipotent.Analysis.NativeRallisTest
import CombUnipotent.Analysis.NativeRallisZero

/-!
# Corrected JAMS 7.10 on every summand

Overconvergence and the positive test are unconditional. The equality of the two
quotients uses only compact admissibility. For a nonzero source the registered
version obtains this from closure of the smooth category under full lifting.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open Theory Theory.GoodIntegral Symplectic Symplectic.Two Heisenberg
open QuotientDual Sharp BMSZ.Analysis.SectionTen.Moment
open OscillatorChoice.Rallis
attribute [local instance] Two.model_poly polynormable_quotient StarExact.full_t2
  StarExact.full_smul

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable {S A U R : ClassicalGroup} {l m n k κ : ℕ}
  (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)
  (h : Appears S.sig A.sig U.sig k κ)

/-- Compare the actual projection on classes and the pairing on the Rallis
summand. This predicate is used only as the conclusion of the comparison. -/
def ScalarComparison {a b c} (I : d.ScalarIntegral p a b c) : Prop :=
  let Ω := d.linearOscillator p
  let π := unitRep S.linearPart
  I.form.ker = differences Ω π ∧
  (∃ e : (CompletedTensor ℂ (Model n) ⧸ differences Ω π) ≃L[ℂ]
        (CompletedTensor ℂ (Model n) ⧸ I.form.ker),
      (∀ z, e ((differences Ω π).mkQ z) = I.form.ker.mkQ z) ∧
      ∀ g z, e (Symplectic.full Ω π g z) = (Symplectic.target Ω).onQuotient I g (e z)) ∧
  Nonempty (PairedEquiv (residual d.ambient) (conjugateAction (residual d.ambient))
    (conjugatePair (Average.haar d h)) ((Symplectic.target Ω).onQuotient I)
    ((Symplectic.target Ω).onRight I) (Pairing.reduce I.form))

theorem scalar_comparison {a b c} (I : d.ScalarIntegral p a b c)
    (ha : Admissible R.dk R.native.K.subtype (residual d.ambient)) :
    d.ScalarComparison p h I :=
  ⟨d.scalar_kernel p h I ha,d.scalar_isomorphism p h I ha,⟨(d.scalar_paired p h I ha).choose⟩⟩

include h in
/-- The integral and projection at the fixed Haar normalization exist
before any compact multiplicity or duality hypothesis is used. -/
theorem scalar_exists :
    Overconvergent R S.linearPart (unitRep S.linearPart) (LinearMap.mul ℂ ℂ) ∧
    ∃ a b c, ∃ I : d.ScalarIntegral p a b c, 0 < c ∧
      Projects (d.linearOscillator p) I (unitRep S.linearPart) ∧
      ∃ r : ℝ, 0 < r ∧ I.form (pureTensor 1 (SiegelVacuum.vector n))
        (pureTensor 1 (SiegelVacuum.vector n)) = r := by
  have hμ : -(κ : ℝ)-1 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) κ]
  obtain ⟨a,b,c,I,hc,hp,_⟩ := unit_integral (d.linear_model p) d.linear_dual
    (d.scalar_size (h.margins hμ).1.middle)
  exact ⟨d.scalar_overconvergent h,a,b,c,I,hc,hp,d.scalar_positive p h I⟩

theorem lemma_7_10 {L : LocalData} [LocalAssumptions L]
    (hd : 0 < S.sig.dim → (d.scalarPair p).howePair ∈ L.howePairs) :
    Overconvergent R S.linearPart (unitRep S.linearPart) (LinearMap.mul ℂ ℂ) ∧
    ∃ a b c, ∃ I : d.ScalarIntegral p a b c, 0 < c ∧
      Projects (d.linearOscillator p) I (unitRep S.linearPart) ∧ d.ScalarComparison p h I := by
  obtain ⟨ho,a,b,c,I,hc,hp,_⟩ := d.scalar_exists p h
  exact ⟨ho,a,b,c,I,hc,hp,d.scalar_comparison p h I (d.rallis_admissible p h hd)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
