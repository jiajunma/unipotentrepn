import CombUnipotent.Theory.GoodIntegralOscillatorLadderFactorization

/-! # The actual source relations after a change of Schrödinger coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Orbital
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

def quotient (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) :
    Model n →L[ℂ] Space d.ambient :=
  (proj (Symplectic.source d.ambient)).comp (turnModel k).op.symm.toContinuousLinearMap

def nullSpace (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) :=
  (quotient d k).toLinearMap.ker

theorem quotient_onto (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) :
    Function.Surjective (quotient d k) :=
  (relations (Symplectic.source d.ambient)).mkQ_surjective.comp (turnModel k).op.symm.surjective

theorem relation_closed : IsClosed (nullSpace d k : Set (Model n)) :=
  (quotient d k).isClosed_ker

def operator (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) (g : S.G) :=
  moved k (d.ambient.atPoint (1,g))

theorem congruent (g : S.G) (u : Model n) : (operator d k g).op u - u ∈ nullSpace d k := by
  let a := Symplectic.source d.ambient
  let T := (turnModel k).op
  change Submodule.Quotient.mk (T.symm (T (a g (T.symm u)) - u)) = (0 : StarExact.Full a)
  rw [map_sub,ContinuousLinearEquiv.symm_apply_apply]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,T.symm u,rfl⟩)

theorem inverse (g : S.G) (u : Model n) :
    (operator d k g⁻¹).op ((operator d k g).op u) = u := by
  change rotated d k (rotated d k u g) g⁻¹ = u
  rw [rotated_mul,inv_mul_cancel,rotated_one]

def Decomposes (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) : Prop :=
  ∀ g : S.G, Nonempty (Factors (nullSpace d k) (operator d k g))

theorem test (hd : Decomposes d k) {u : Model n} (hu : u ∈ algebraic n) :
    ∃ v : Model n, quotient d k v = quotient d k u ∧
      ∀ g : S.G, Positive.Nonnegative (Heisenberg.pairing (rotated d k v g) v) := by
  obtain ⟨v,hv,hc⟩ := Ladder.witness (nullSpace d k) hu
  have he : quotient d k (u-v) = 0 := hv
  rw [map_sub,sub_eq_zero] at he
  exact ⟨v,he.symm,fun g ↦ hc _ _ (hd g).some (hd g⁻¹).some (inverse g)⟩

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
