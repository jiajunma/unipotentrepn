import CombUnipotent.AC.JointTests
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Dominant polynomial tests use at most the number of parameters -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}

open MvPolynomial

variable {n k : ℕ} {A : Type} {S : Set A} {f : A → Fin n → ℂ}

theorem dominant_polynomials (p : Fin n → MvPolynomial (Fin k) ℂ)
    (h : Dominant Set.univ (fun z ↦ fun i ↦ eval z (p i))) : n ≤ k := by
  have hi : AlgebraicIndependent ℂ p := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    apply h
    intro z _
    have he : eval z (aeval p q) = eval (fun i ↦ eval z (p i)) q := by
      clear hq
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add a b ia ib => rw [map_add,map_add,ia,ib,map_add]
      | mul_X a i ia => rw [map_mul,map_mul,ia,aeval_X,map_mul,eval_X]
    rw [← he,hq,map_zero]
  have ht := hi.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at ht
  simpa using ht

/-- Dominance survives the introduction of a common scale as a new first coordinate. -/
theorem scale (h : Dominant S f) {B : Type} {T : Set B} (F : B → Fin (n+1) → ℂ)
    (hs : ∀ y ∈ S, ∀ t : ℂ, ∃ z ∈ T, F z = Fin.cons t (fun i ↦ t * f y i)) :
    Dominant T F := by
  intro p hp
  apply (mul_eq_zero.mp (show X (0 : Fin (n+1)) * p = 0 from ?_)).resolve_left (X_ne_zero _)
  apply MvPolynomial.funext
  intro z
  rw [map_mul,eval_X,map_zero]
  by_cases hz : z 0 = 0
  · rw [hz,zero_mul]
  refine mul_eq_zero.mpr (Or.inr ?_)
  let L : Fin (n+1) → MvPolynomial (Fin n) ℂ := Fin.cons (C (z 0))
    (fun i ↦ C (z 0) * X i)
  have he (w : Fin n → ℂ) :
      (fun i ↦ eval w (L i)) = Fin.cons (z 0) (fun i ↦ z 0 * w i) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [L]
  let u (i : Fin n) := z i.succ / z 0
  have hu : (fun i ↦ eval u (L i)) = z := by
    rw [he]
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    rw [Fin.cons_succ]
    unfold u
    field_simp
  have h₀ := h.extend p L (fun x hx ↦ by
    obtain ⟨b,hb,hv⟩ := hs x hx (z 0)
    rw [he,← hv]
    exact hp b hb) u
  rwa [hu] at h₀

end BMSZ.AC.Boundary
