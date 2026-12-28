import CombUnipotent.Theory.SiegelCongruencePair
import CombUnipotent.Theory.GoodIntegralOscillatorCompactEquivariance

/-! # Stable detection in the symmetric Fischer space -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

open Proj

theorem detect {U : Submodule ℂ (Poly (Slot (Fin n)))} (hu : Stable U)
    (hs : ∀ v ∈ U, Symmetric v) (h : Model p x) (hq : q ∈ U) (hn : pairing p q ≠ 0) :
    p ∈ U := by
  obtain ⟨T,ht,w,hw,hm,hq',hk⟩ := stable_match hu p q hq
  have he : Highest w (fun r ↦ (2 * (x r : ℂ))) := by
    refine ⟨hs _ (ht hw),?_,?_⟩
    · intro r t hr
      have he := hm.eigen hw (hk r t _ hw) (by rw [opposite_row]; exact hk t r)
        (c := 0) (by rw [h.highest.raise _ _ hr,zero_smul])
      exact he.trans (zero_smul _ _)
    intro r
    exact hm.eigen hw (hk r r _ hw) (by rw [opposite_row]; exact hk r r) (h.degree r)
  obtain ⟨c,hc⟩ := SiegelSymmetric.unique h.highest he h.ne
  have hn' : c ≠ 0 := by
    intro hz
    have hv := hm _ hq'
    rw [hc,hz,zero_smul,zero_left] at hv
    exact hn hv.symm
  rw [hc] at hw
  simpa only [inv_smul_smul₀ hn'] using U.smul_mem c⁻¹ (ht hw)

theorem adjacent_tensor {i : Fin n} (h : Adjacent x y i) :
    ∃ a p q, Model p (liftWeight x a) ∧ Model q (liftWeight y a) ∧
      ∀ U : Submodule ℂ (Poly (Slot (Fin n))),
        Stable U → (∀ v ∈ U, Symmetric v) →
        entry i i * p ∈ U → q ∈ U := by
  obtain ⟨a,p,q,hp,hq,hn⟩ := adjacent_pair h
  refine ⟨a,p,q,hp,hq,fun U hu hs he ↦ detect hu hs hq he ?_⟩
  rw [entry_diag,mul_comm (X _),← adjoint]
  intro h₀
  change pairing (pderiv (diagonal i) q) p = 0 at h₀
  rw [h₀,Complex.zero_re] at hn
  exact lt_irrefl _ hn

end BMSZ.Theory.SiegelCongruence
