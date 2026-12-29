import CombUnipotent.AC.CancelTest
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Testing dominant images by genuine curves through a single point -/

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

open MvPolynomial Filter
open scoped Topology

variable {n : ℕ}

/-- Substitution at a fixed centre preserves a nonzero polynomial. -/
theorem displace (b : Fin n → ℂ) {p : MvPolynomial (Fin n) ℂ} (h : p ≠ 0) :
    ∃ q : MvPolynomial (Fin (n+1)) ℂ, q ≠ 0 ∧
      ∀ t : ℂ, ∀ w : Fin n → ℂ, eval (Fin.cons t w) q =
        eval (fun i ↦ b i + t * w i) p := by
  let L : Fin n → MvPolynomial (Fin (n+1)) ℂ :=
    fun i ↦ C (b i) + X 0 * X i.succ
  have he (t : ℂ) (w : Fin n → ℂ) :
      eval (Fin.cons t w) (aeval L p) = eval (fun i ↦ b i + t * w i) p := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q ih jh => rw [map_add,map_add,ih,jh,map_add]
    | mul_X p i ih => rw [map_mul,map_mul,ih,aeval_X,map_mul,eval_X]; simp [L]
  refine ⟨aeval L p,?_,he⟩
  intro hz
  apply h
  apply MvPolynomial.funext
  intro w
  have hh := he 1 (fun i ↦ w i - b i)
  have ha : (fun i ↦ b i + 1 * (w i - b i)) = w := by funext i; ring
  rw [hz,map_zero,ha] at hh
  exact hh.symm

/-- The curves only have to give scalar derivatives for the chosen coordinates. -/
def Directions {A : Type} (S : Set A) (f : A → Fin n → ℂ) (b : Fin n → ℂ) : Prop :=
  ∀ v : Fin n → ℂ, ∃ c : ℂ → A, (∀ t, c t ∈ S) ∧ f (c 0) = b ∧
    ∀ i, HasDerivAt (fun t ↦ f (c t) i) (v i) 0

theorem Directions.dominant {A : Type} {S : Set A} {f : A → Fin n → ℂ} {b : Fin n → ℂ}
    (h : Directions S f b) : Dominant S f := by
  intro p hp
  by_contra hn
  obtain ⟨q,hq,he⟩ := displace b hn
  obtain ⟨a,r,hr,ha⟩ := cancel_test hq
  apply hr
  apply MvPolynomial.funext
  intro v
  obtain ⟨c,hc,hb,hd⟩ := h v
  let d (t : ℂ) (i : Fin n) := t⁻¹ * (f (c t) i - b i)
  let z (t : ℂ) : Fin (n+1) → ℂ := Fin.cons t (d t)
  have hz : Tendsto z (𝓝[≠] 0) (𝓝 (Fin.cons (0:ℂ) v)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact nhdsWithin_le_nhds
    simpa only [z,d,Fin.cons_succ,zero_add,hb,smul_eq_mul] using (hd j).tendsto_slope_zero
  have ht : Tendsto (fun t ↦ eval (z t) a) (𝓝[≠] 0) (𝓝 (eval v r)) := by
    rw [← (ha v).2]
    exact a.continuous_eval.continuousAt.tendsto.comp hz
  have hu : ∀ᶠ t in 𝓝[≠] (0:ℂ), eval (z t) a = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t hne
    have hn : t ≠ 0 := hne
    apply (ha (d t)).1 t hn
    have hv : (fun i ↦ b i + t * d t i) = f (c t) := by
      funext i
      rw [show d t i = t⁻¹ * (f (c t) i - b i) from rfl,← mul_assoc,
        mul_inv_cancel₀ hn,one_mul]
      abel
    rw [he,hv,hp _ (hc t)]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hu.mono fun _ h ↦ h.symm))

end BMSZ.AC.Boundary
