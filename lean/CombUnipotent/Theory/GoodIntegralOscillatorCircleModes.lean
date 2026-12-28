import CombUnipotent.Theory.GoodIntegralOscillatorCircleStable

/-! # Propagation from both degree-one modes to every nonconstant mode -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)
  {N : Submodule ℂ L.X} (hN : IsClosed (N : Set L.X))
  (hA : ∀ g x, x ∈ N → L.τ g x ∈ N)

theorem ascending (e : ℤ → L.X)
    (s : ∀ n : ℤ, e n ∈ N → ((n:ℂ)+1) • e (n+1) + (1-(n:ℂ)) • e (n-1) ∈ N)
    (h : e 1 ∈ N) {n : ℤ} (hn : 0 < n) : e n ∈ N := by
  suffices ∀ m : ℕ, e (m+1) ∈ N ∧ (m:ℂ) • e m ∈ N by
    obtain ⟨m,hm⟩ : ∃ m : ℕ, (m:ℤ)+1 = n := ⟨(n-1).toNat,by omega⟩
    exact hm ▸ (this m).1
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have a := s (m+1) ih.1
    push_cast at a ⊢
    rw [add_sub_cancel_right,show (1:ℂ) - (m+1) = -(m:ℂ) by ring,neg_smul] at a
    have hα : (m:ℂ)+1+1 ≠ 0 := by exact_mod_cast (show m+1+1 ≠ 0 by omega)
    exact ⟨cancel hα ((N.add_mem_iff_left (N.neg_mem ih.2)).mp a),N.smul_mem _ ih.1⟩

theorem all_modes (e : ℤ → L.X)
    (s : ∀ n : ℤ, e n ∈ N → ((n:ℂ)+1) • e (n+1) + (1-(n:ℂ)) • e (n-1) ∈ N)
    (hp : e 1 ∈ N) (hm : e (-1) ∈ N) {n : ℤ} (hn : n ≠ 0) : e n ∈ N := by
  rcases hn.lt_or_gt with h|h
  · have hs (m : ℤ) (he : e (-m) ∈ N) :
        ((m:ℂ)+1) • e (-(m+1)) + (1-(m:ℂ)) • e (-(m-1)) ∈ N := by
      rw [show -(m+1) = -m-1 by omega,show -(m-1) = -m+1 by omega,add_comm]
      simpa only [Int.cast_neg,neg_add_eq_sub,sub_neg_eq_add,add_comm (1:ℂ)] using s (-m) he
    simpa only [neg_neg] using ascending (N := N) (fun m ↦ e (-m)) hs hm (neg_pos.mpr h)
  exact ascending e s hp h

include hs hc hk hψ hN hA in
theorem propagate (hp : ∀ x, mode B 1 x → x ∈ N)
    (hm : ∀ x, mode B (-1) x → x ∈ N)
    {n : ℤ} (hn : n ≠ 0) {x : L.X} (hx : mode B n x) : x ∈ N := by
  choose e he using fun n ↦ exists_mode B hs hc hk hψ n
  have h : x = e n := B.inj (ContinuousMap.ext fun a ↦ (hx a).trans ((he n a).symm))
  rw [h]
  exact all_modes e (fun m hy ↦ stable B hs hc hk hψ hN hA (he m) hy (he _) (he _))
    (hp _ (he _)) (hm _ (he _)) hn

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
