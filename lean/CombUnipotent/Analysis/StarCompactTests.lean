import CombUnipotent.Analysis.StarCompactMatch

/-! # Presenting a star integral by its pure dual tests -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
variable {G E F X Y : Type*}
  [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {A : G → Pairing E F}
  {a : G → U →L[ℂ] U} {b : G → W →L[ℂ] W}
  {p : CompletedTensor E U →L[ℂ] X} {q : CompletedTensor E W →L[ℂ] Y}

open CompletedTensor

/-- The quotient map and the pure dual tests of the integral. The output
may already have been transported by a topological isomorphism. -/
structure IntegralTests (dg : Measure G) (A : G → Pairing E F) (B : Pairing U V)
    (a : G → U →L[ℂ] U) (p : CompletedTensor E U →L[ℂ] X) where
  onto : Function.Surjective p
  opened : IsOpenMap p
  entry : CompletedTensor E U → F → V → ℂ
  first : ∀ y v, ∃ L : CompletedTensor E U →L[ℂ] ℂ, ∀ z, entry z y v = L z
  last : ∀ z y, ∃ L : V →L[ℂ] ℂ, ∀ v, entry z y v = L v
  zero : ∀ z, p z = 0 ↔ ∀ y v, entry z y v = 0
  absolute : ∀ x u y v, Integrable (fun g ↦ A g x y * B (a g u) v) dg
  pure : ∀ x u y v, entry (pureTensor x u) y v = ∫ g, A g x y * B (a g u) v ∂dg

namespace IntegralTests

variable {B' : G → Pairing U V} {P : Seminorm ℂ (CompletedTensor E U)}
  {Q : Seminorm ℂ (CompletedTensor F V)} {c : ℝ}

/-- Every matrix integral has these tests, by density on the dual tensor. -/
def matrix [IsTopologicalAddGroup F] [IsTopologicalAddGroup V] (I : MatrixIntegral dg A B' P Q c)
    (he : ∀ g u v, B' g u v = B (a g u) v) :
    IntegralTests dg A B a I.form.ker.mkQL where
  onto := I.form.ker.mkQ_surjective
  opened := I.form.ker.isOpenMap_mkQ
  entry z y v := I.form z (pureTensor y v)
  first y v := ⟨⟨I.form.flip (pureTensor y v),
    I.continuous_form.comp (continuous_id.prodMk continuous_const)⟩,fun _ ↦ rfl⟩
  last z y := by
    have hc : Continuous (fun v : V ↦ pureTensor y v) :=
      continuous_pureTensor.comp (continuous_const.prodMk continuous_id)
    exact ⟨⟨(I.form z).comp (CompletedTensor.pure y),
      I.continuous_form.comp (continuous_const.prodMk hc)⟩,fun _ ↦ rfl⟩
  zero z := by
    refine (Submodule.Quotient.mk_eq_zero I.form.ker).trans ?_
    rw [LinearMap.mem_ker]
    constructor
    · intro h y v
      rw [h,LinearMap.zero_apply]
    · intro h
      let L : CompletedTensor F V →L[ℂ] ℂ := ⟨I.form z,
        I.continuous_form.comp (continuous_const.prodMk continuous_id)⟩
      have e : L = 0 := CompletedTensor.ext _ _ h
      exact congrArg ContinuousLinearMap.toLinearMap e
  absolute x u y v := by
    simpa only [he] using I.integrable x u y v
  pure x u y v := by simp only [I.formula,he]

variable (T : IntegralTests dg A B a p)

def transport (e : X ≃L[ℂ] Y) :
    IntegralTests dg A B a (e.toContinuousLinearMap.comp p) where
  onto := e.surjective.comp T.onto
  opened := e.isOpenMap.comp T.opened
  entry := T.entry
  first := T.first
  last := T.last
  zero z := (map_eq_zero_iff e e.injective).trans (T.zero z)
  absolute := T.absolute
  pure := T.pure

/-- Move a twist or a change of linear model across a coefficient. -/
def shift {A' : G → Pairing E F} {a' : G → U →L[ℂ] U}
    (he : ∀ g x u y v, A' g x y * B (a' g u) v = A g x y * B (a g u) v) :
    IntegralTests dg A' B a' p where
  onto := T.onto
  opened := T.opened
  entry := T.entry
  first := T.first
  last := T.last
  zero := T.zero
  absolute x u y v := by simp_rw [he]; exact T.absolute x u y v
  pure x u y v := by simp_rw [he]; exact T.pure x u y v

end IntegralTests

end BMSZ.Analysis.StarExact
