import CombUnipotent.Theory.JAMSJetDual
import CombUnipotent.Theory.JAMSAdjointGenerators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-! # Vanishing derivatives and separation in the algebraic enveloping space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem jet_constant {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℂ → V} {u v : V} (hp : FiniteJet
    p u) (hc : ∀ t, p t = v) :
    u = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ u).mp
  intro L
  have hjet := jet_dual hp L
  rw [show p = fun _ ↦ v from funext hc] at hjet
  exact hjet.unique (hasDerivAt_const (0 : ℂ) (L v))

theorem jet_translate_zero {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℂ → V} (hp : ∀ s,
    FiniteJet (fun t ↦ p (s + t)) 0) (L : V →ₗ[ℂ] ℂ) (s : ℂ) :
    HasDerivAt (fun t ↦ L (p t)) 0 s := by
  have h0 : HasDerivAt (fun t ↦ L (p (s + t))) 0 0 := by
    simpa using jet_dual (hp s) L
  have h1 : HasDerivAt (fun t ↦ L (p (s + t))) 0 (s - s) := by
    rw [sub_self]
    exact h0
  have h2 := HasDerivAt.comp_sub_const s s h1
  change HasDerivAt (fun y ↦ L (p (s + (y - s)))) 0 s at h2
  have heq : (fun y ↦ L (p (s + (y - s)))) = (fun t ↦ L (p t)) := by
    funext y
    have hy : s + (y - s) = y := by ring
    rw [hy]
  rw [heq] at h2
  exact h2

theorem dual_const {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℂ → V} (h : ∀ L : V →ₗ[ℂ] ℂ, ∀ t,
    HasDerivAt (fun s ↦ L (p s)) 0 t) (t : ℂ) :
    p t = p 0 := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, sub_eq_zero]
  exact is_const_of_deriv_eq_zero (fun z ↦ (h L z).differentiableAt)
    (fun z ↦ (h L z).deriv) t 0

theorem central_of_generators {f : Family} {n : ℕ} (u : f.U n) (h : ∀ x : f.Lie n, ι ℂ x * u = u *
    ι ℂ x) :
    u ∈ Subalgebra.center ℂ (f.U n) := by
  rw [Subalgebra.mem_center_iff]
  intro v
  refine enveloping_induction (fun w ↦ w * u = u * w) (fun c ↦ Algebra.commutes c u) h ?_ ?_ v
  · intro a b ha hb
    rw [add_mul, mul_add, ha, hb]
  · intro a b ha hb
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

end BMSZ.Theory.Paper.JAMS.Family
