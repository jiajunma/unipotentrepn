import CombUnipotent.Theory.SiegelStepsSubgroup

/-! # Splitting the compact fixed vectors into at most two scalar lines -/

noncomputable section

namespace BMSZ.Theory.SiegelSteps
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelResidual
open GoodIntegral.OscillatorChoice.Rallis

variable {R : ClassicalGroup} {L : Sections R} {M N V W : Submodule ℂ L.X}

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

open SiegelBarrier
variable {χ : R.native.K →* ℂ}

def OnLine (L : Sections R) (χ : R.native.K →* ℂ) (v : L.X) :=
  ∀ a : R.native.K, L.τ a.val v = χ a • v

variable {v : L.X} (hv : ∀ k : R.native.K, χ k = 1 → L.τ k.val v = v)

include hv in
theorem translate (k a : R.native.K) (h : χ k = χ a) : L.τ k.val v = L.τ a.val v := by
  have hh : χ (a⁻¹*k) = 1 := by
    rw [map_mul,h,← map_mul,inv_mul_cancel,map_one]
  conv_rhs => rw [← hv (a⁻¹*k) hh]
  change L.τ k.val v = (L.τ a.val * L.τ (a⁻¹*k).val) v
  rw [← map_mul]
  simp

include hv in
theorem signs (hs : ∀ k, χ k ^ 2 = 1) (a : R.native.K) (ha : χ a = -1) :
    OnLine L 1 (v + L.τ a.val v) ∧ OnLine L χ (v - L.τ a.val v) := by
  have he (k : R.native.K) : L.τ k.val (L.τ a.val v) = L.τ (k*a).val v := by
    change (L.τ k.val * L.τ a.val) v = _
    rw [← map_mul]
    rfl
  constructor
  · intro k
    rw [map_add,he,MonoidHom.one_apply,one_smul]
    rcases sq_eq_one_iff.mp (hs k) with h|h
    · rw [hv k h,translate hv (k*a) a (by rw [map_mul,h,one_mul])]
    rw [translate hv k a (h.trans ha.symm),hv (k*a) (by rw [map_mul,h,ha]; norm_num),add_comm]
  intro k
  rw [map_sub,he]
  rcases sq_eq_one_iff.mp (hs k) with h|h
  · rw [hv k h,translate hv (k*a) a (by rw [map_mul,h,one_mul]),h,one_smul]
  rw [translate hv k a (h.trans ha.symm),hv (k*a) (by rw [map_mul,h,ha]; norm_num),h,
    neg_smul,one_smul,neg_sub]

include hv in
theorem new_line (hs : ∀ k, χ k ^ 2 = 1) (hN : Subrepresentation L.τ N)
    (hn : v ∈ N) (hm : v ∉ M) :
    ∃ ω ∈ ({1,χ} : Finset (R.native.K →* ℂ)), ∃ w ∈ N, w ∉ M ∧ OnLine L ω w := by
  by_cases h : ∀ a, χ a = 1
  · exact ⟨1,by simp,v,hn,hm,fun k ↦ by rw [hv k (h k),MonoidHom.one_apply,one_smul]⟩
  push Not at h
  obtain ⟨a,ha⟩ := h
  have hp := hN.2 a.val v hn
  obtain ⟨hi,hj⟩ := signs hv hs a ((sq_eq_one_iff.mp (hs a)).resolve_left ha)
  by_cases h' : v + L.τ a.val v ∈ M
  · refine ⟨χ,by simp,_,N.sub_mem hn hp,fun h'' ↦ hm ?_,hj⟩
    have he : (2:ℂ) • v ∈ M := by
      rw [two_smul]
      convert M.add_mem h' h'' using 1
      abel
    simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using M.smul_mem (2:ℂ)⁻¹ he
  exact ⟨1,by simp,_,N.add_mem hn hp,h',hi⟩

def lines (L : Sections R) (χ : R.native.K →* ℂ) (M : Submodule ℂ L.X) :=
  ({1,χ} : Finset (R.native.K →* ℂ)).filter fun ω ↦ ∃ w ∈ M, w ≠ 0 ∧ OnLine L ω w

include B in
theorem strict_lines (hs : ∀ k, χ k ^ 2 = 1) (hN : Subrepresentation L.τ N)
    (he : M ≤ N) (hw : ∃ v ∈ N, v ∉ M ∧ ∀ k : R.native.K, χ k = 1 → L.τ k.val v = v) :
    lines L χ M ⊂ lines L χ N := by
  obtain ⟨w,hn,hm,hk⟩ := hw
  obtain ⟨ω,ho,y,hy,ha,hb⟩ := new_line hk hs hN hn hm
  constructor
  · intro η hη
    obtain ⟨hi,x,hx,h0,h₁⟩ := Finset.mem_filter.mp hη
    exact Finset.mem_filter.mpr ⟨hi,x,he hx,h0,h₁⟩
  intro h
  have hy' : y ≠ 0 := fun eq ↦ ha (eq.symm ▸ M.zero_mem)
  obtain ⟨_,x,hx,hx0,h₁⟩ := Finset.mem_filter.mp
    (h (show ω ∈ lines L χ N from Finset.mem_filter.mpr ⟨ho,y,hy,hy',hb⟩))
  apply ha
  rw [SiegelTypes.line B h₁ hb hx0]
  exact M.smul_mem _ hx

end BMSZ.Theory.SiegelSteps
