import CombUnipotent.Theory.JAMSJetCalculus

/-! # Differentiable matrix curves, linear restrictions and products -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem jet_injective {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type} [AddCommGroup W] [Module
    ℂ W] {p : ℂ → V} {u : V} (L : V →ₗ[ℂ] W) (h : Function.Injective L) :
    FiniteJet (fun t ↦ L (p t)) (L u) ↔ FiniteJet p u := by
  obtain ⟨Q, hQ, hQu⟩ := jet_mono (p := p) (u := u) L h
  constructor
  · intro hp
    have hjet := jet_map hp Q
    have hfun : (fun t ↦ Q (L (p t))) = p := funext hQ
    rw [hfun, hQu] at hjet
    exact hjet
  · intro hp
    exact jet_map hp L

theorem jet_mul {A : Type} [Ring A] [Algebra ℂ A] {p q : ℂ → A} {u v : A} (hp : FiniteJet p u) (hq
    : FiniteJet q v) :
    FiniteJet (fun t ↦ p t * q t) (u * q 0 + p 0 * v) := by
  induction hp with
  | const c =>
      simpa only [zero_mul, zero_add] using jet_mul_left hq c
  | add hp₁ hp₂ ih₁ ih₂ =>
      simp only [add_mul]
      rw [add_add_add_comm]
      exact FiniteJet.add ih₁ ih₂
  | smul ha hp ih =>
      simpa only [smul_mul_assoc, add_mul, smul_add, add_assoc] using
        FiniteJet.smul ha ih

theorem jet_conjugate_lie {f : Family} {n : ℕ} {p : ℂ → f.Lie n} {u : f.Lie n} (hp : FiniteJet p u)
    :
    FiniteJet (fun t ↦ ι ℂ (p t)) (ι ℂ u) := by
  exact jet_map hp (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n).toLinearMap

theorem jet_commutator {A : Type} [Ring A] [Algebra ℂ A] {p : ℂ → A} {u : A} (hp : FiniteJet p u)
    (a : A) :
    FiniteJet (fun t ↦ a * p t - p t * a) (a * u - u * a) := by exact jet_map hp (LinearMap.mulLeft ℂ a - LinearMap.mulRight ℂ a)

end BMSZ.Theory.Paper.JAMS.Family
