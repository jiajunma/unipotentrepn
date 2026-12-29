import CombUnipotent.Theory.GoodOscillatorHarishChandra
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial functions of one variable for the invariant center

Only separate polynomiality is needed on a translated partition grid.
The subalgebra formulation allows linear separation of a vector of
evaluations from the polynomial functions.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical

def polynomials : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | ∃ p : Polynomial ℂ, ∀ t, p.eval t = f t}
  mul_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun t ↦ by rw [Polynomial.eval_mul,hp,hq];rfl⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun t ↦ by rw [Polynomial.eval_add,hp,hq];rfl⟩
  algebraMap_mem' c := ⟨Polynomial.C c,fun t ↦ by rw [Polynomial.eval_C];rfl⟩

theorem scalar (c : ℂ) : (fun _ : ℂ ↦ c) ∈ polynomials :=
  ⟨Polynomial.C c,fun _ ↦ Polynomial.eval_C⟩

theorem variable_mem : (fun t : ℂ ↦ t) ∈ polynomials :=
  ⟨Polynomial.X,fun _ ↦ Polynomial.eval_X⟩

theorem infinite_eq {f g : ℂ → ℂ} (hf : f ∈ polynomials) (hg : g ∈ polynomials)
    (e : Set.Infinite {t | f t = g t}) : f = g := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have he : p = q := p.eq_of_infinite_eval_eq q (by simp only [hp,hq];exact e)
  exact funext fun t ↦ (hp t).symm.trans (he ▸ hq t)

theorem shifted_eq {f g : ℂ → ℂ} (hf : f ∈ polynomials) (hg : g ∈ polynomials)
    (a : ℂ) (e : ∀ i : ℕ, f (a+i) = g (a+i)) : f = g := by
  have hi : Function.Injective (fun i : ℕ ↦ a+(i : ℂ)) := by
    intro i j h
    exact Nat.cast_injective (add_left_cancel h)
  exact infinite_eq hf hg ((Set.infinite_range_of_injective hi).mono (by
    rintro _ ⟨i,rfl⟩
    exact e i))

theorem detect {f : ℂ → ℂ}
    (h : ∀ q : Module.Dual ℂ (ℂ → ℂ), polynomials.toSubmodule ≤ LinearMap.ker q → q f = 0) :
    f ∈ polynomials := by
  by_contra hn
  obtain ⟨q,hq,hk⟩ := Submodule.exists_le_ker_of_notMem (p := polynomials.toSubmodule) hn
  exact hq (h q hk)

end BMSZ.Howe.CenterTransfer
