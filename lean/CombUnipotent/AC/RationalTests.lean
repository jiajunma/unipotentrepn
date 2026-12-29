import CombUnipotent.AC.IndependentTests

/-! # Rational tests on a parameter relation with common nonvanishing denominators -/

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

variable {k n : ℕ} {A : Type} {S : Set A} {f : A → Fin n → ℂ}

/-- A relation allows several parameter points over the same matrix. -/
def Ratio (R : A → (Fin k → ℂ) → Prop) (u : A → ℂ) : Prop :=
  ∃ p q : MvPolynomial (Fin k) ℂ, ∀ y z, R y z →
    eval z q ≠ 0 ∧ eval z p = eval z q * u y

variable {R : A → (Fin k → ℂ) → Prop}

theorem common_denominator (h : ∀ i, Ratio R (fun y ↦ f y i)) :
    ∃ (q : MvPolynomial (Fin k) ℂ) (p : Fin n → MvPolynomial (Fin k) ℂ),
      ∀ y z, R y z → eval z q ≠ 0 ∧ ∀ i, eval z (p i) = eval z q * f y i := by
  choose p q he using h
  refine ⟨∏ i, q i,fun i ↦ (∏ j ∈ Finset.univ.erase i, q j) * p i,fun y z hz ↦ ?_⟩
  constructor
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (he i y z hz).1)
  intro i
  rw [map_mul,(he i y z hz).2,← mul_assoc,← map_mul,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

/-- Introduce one new parameter for all tests, including the empty family. -/
theorem rational_bound (hs : ∀ y ∈ S, ∃ z, R y z) (h : Dominant S f)
    (hr : ∀ i, Ratio R (fun y ↦ f y i)) : n ≤ k := by
  obtain ⟨q,p,he⟩ := common_denominator hr
  let lift (a : MvPolynomial (Fin k) ℂ) : MvPolynomial (Fin (k+1)) ℂ :=
    X 0 * rename Fin.succ a
  let P : Fin (n+1) → MvPolynomial (Fin (k+1)) ℂ := Fin.cons (lift q) (fun i ↦ lift (p i))
  apply Nat.le_of_succ_le_succ
  apply dominant_polynomials P
  apply scale h
  intro y hy t
  obtain ⟨z,hz⟩ := hs y hy
  obtain ⟨hne,hp⟩ := he y z hz
  let w : Fin (k+1) → ℂ := Fin.cons (t / eval z q) z
  have hw (a : MvPolynomial (Fin k) ℂ) : eval w (lift a) = t / eval z q * eval z a := by
    rw [show lift a = X 0 * rename Fin.succ a from rfl,map_mul,eval_X,eval_rename,
      show w ∘ Fin.succ = z from funext fun i ↦ Fin.cons_succ _ _ i]
    rfl
  refine ⟨w,Set.mem_univ _,?_⟩
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change eval w (lift q) = t
    rw [hw,div_mul_cancel₀ t hne]
  simp only [P,Fin.cons_succ,hw,hp,← mul_assoc,div_mul_cancel₀ t hne]

end BMSZ.AC.Boundary
