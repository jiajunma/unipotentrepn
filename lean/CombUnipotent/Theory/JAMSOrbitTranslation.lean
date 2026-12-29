import CombUnipotent.Theory.JAMSFlowLines
import CombUnipotent.Theory.JAMSCoverAction
import CombUnipotent.Theory.JAMSJetCalculus
import CombUnipotent.Analytic.UnitGeneration

/-! # Translation of exponential orbits and generation of the linear group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Analytic
open scoped Matrix.Norms.Operator

theorem curve_translate {f : Family} {n : ℕ} (x : f.Lie n) (u : f.U n) (s t : ℂ) :
    curve x u (s + t) = f.fullAction n (expPath x s) (curve x u t) := by
  simp only [curve, expPath_add, map_mul, AlgEquiv.mul_apply]

theorem curve_shift_zero {f : Family} {n : ℕ} (x : f.Lie n) (u : f.U n) (h : FiniteJet (curve x u)
    0) (s : ℂ) :
    FiniteJet (fun t ↦ curve x u (s + t)) 0 := by
  let a := f.fullAction n (expPath x s)
  have ha := jet_map h a.toLinearMap
  rw [map_zero] at ha
  have hfun : (fun t ↦ curve x u (s + t)) =
      (fun t ↦ a.toLinearMap (curve x u t)) := by
    funext t
    change f.fullAction n (expPath x (s + t)) u =
      a (f.fullAction n (expPath x t) u)
    dsimp only [a]
    rw [expPath_add, map_mul, AlgEquiv.mul_apply]
  rw [hfun]
  exact ha

theorem linear_exp_fixed {n : ℕ} (u : Family.linear.U n) (h : ∀ x : Family.linear.Lie n, ∀ t : ℂ,
    curve x u t = u) :
    u ∈ Family.linear.invariants n := by
  let φ := (Family.linear.fullAction n).comp (linearUnit n)
  intro g
  change φ g.val u = u
  have hφ : ∀ k : (Mat n)ˣ, φ k u = u := by
    intro k
    have hk : k ∈ Subgroup.closure (Set.range (unitExp : Mat n → (Mat n)ˣ)) := by
      rw [unit_exponential_generation (R := Mat n)]
      simp
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
        rcases hx with ⟨A, rfl⟩
        let x : Family.linear.Lie n := ⟨A, linear_full_matrix A⟩
        have hxpath : expPath x 1 = linearUnit n (unitExp A) := by
          apply Subtype.ext
          change unitExp ((1 : ℂ) • A) = unitExp A
          rw [one_smul]
        change Family.linear.fullAction n (linearUnit n (unitExp A)) u = u
        rw [← hxpath]
        exact h x 1
    | one =>
        simp [map_one]
    | mul a b ha hb ia ib =>
        simp only [map_mul, AlgEquiv.mul_apply, ia, ib]
    | inv a ha ia =>
        apply (φ a).injective
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, ia] <;> rfl
  exact hφ g.val

theorem expPath_linear {n : ℕ} (A : Mat n) :
    expPath (⟨A, linear_full_matrix A⟩ : Family.linear.Lie n) 1 = linearUnit n (unitExp A) := by
  apply Subtype.ext
  change unitExp ((1 : ℂ) • A) = unitExp A
  rw [one_smul]

end BMSZ.Theory.Paper.JAMS.Family
