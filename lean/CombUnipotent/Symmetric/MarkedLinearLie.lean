import CombUnipotent.Symmetric.MarkedStableIntersection
import CombUnipotent.Symmetric.MarkedLinearFrame
import Mathlib.Algebra.Lie.OfAssociative

/-! # The matrix Lie algebras of the real and quaternionic general linear groups -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit Complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {q : Bool} {V : Type*} [AddCommGroup V] [Module ℂ V] (X : LinearData q V)

def jEquiv : V ≃ₗ⋆[ℂ] V :=
  LinearEquiv.ofBijective X.J ⟨X.square.injective, X.square.surjective⟩

theorem jConj_apply (a : End ℂ V) (v : V) :
    (jEquiv X).conj a (X.J v) = X.J (a v) :=
  congrArg (fun w ↦ X.J (a w)) ((jEquiv X).symm_apply_apply v)

theorem jConj_square (a : End ℂ V) : (jEquiv X).conj ((jEquiv X).conj a) = a := by
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := X.square.surjective v
  obtain ⟨z, rfl⟩ := X.square.surjective w
  rw [jConj_apply, jConj_apply, X.square, X.square, map_smul]

def linearConjugation : Conjugation (End ℂ V) where
  op := (jEquiv X).conj.toLinearMap
  sq := jConj_square X
  bracket := by
    intro a b
    change (jEquiv X).conj ⁅a, b⁆ = ⁅(jEquiv X).conj a, (jEquiv X).conj b⁆
    rw [Ring.lie_def, Ring.lie_def, map_sub]
    exact congrArg₂ (· - ·) ((jEquiv X).conj_comp b a) ((jEquiv X).conj_comp a b)

def linearLie : LieSubalgebra ℝ (End ℂ V) := (linearConjugation X).fixed

theorem linear_isForm : IsForm (linearLie X) := (linearConjugation X).isForm

theorem mem_linearLie (a : End ℂ V) :
    a ∈ linearLie X ↔ Intertwines X.J X.J a := by
  change (jEquiv X).conj a = a ↔ _
  constructor
  · intro he v
    rw [← jConj_apply, he]
  · intro h
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := X.square.surjective v
    rw [jConj_apply, h w]

theorem linear_conj_mem (g : X.group) {a : End ℂ V} (ha : a ∈ linearLie X) :
    g.val.conj a ∈ linearLie X := by
  rw [mem_linearLie] at ha ⊢
  intro v
  obtain ⟨u, rfl⟩ := g.val.surjective v
  rw [LinearEquiv.conj_apply_apply, g.val.symm_apply_apply, g.property, ha u,
    g.property, LinearEquiv.conj_apply_apply, g.val.symm_apply_apply]

end BMSZ.Counting.Symmetric.Marked.Cartan
