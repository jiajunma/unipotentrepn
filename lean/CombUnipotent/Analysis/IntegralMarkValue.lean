import CombUnipotent.Analysis.IntegralMarkSurvival

/-! # Evaluation of the twisted line on every primitive target probe -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
variable (r : Reading s (C.momentRight D f) E η χ)
  (v : Vacuum s t γ w z η ν)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f)) (hn : IsNilpotent (C.momentLeft D f))
  (hg : C.d = ordinaryGrade (ordinary γ))

def ProbeValue (s : Cover G D) (t : Cover H C) (ν : H →* ℂ)
    (χ : G → ℂ) (F : ILS) (i : G) (k : H) (n : ℕ) (a : ℂ) :=
  t.vacuum k * s.vacuum i * χ i = ν k * signBit (cell F n a)

variable (m : s.Matches t f i k) (hp : Plain C D f (s.rep i))

theorem parity_odd (h : (-1:ℂ)^n = -1) : n % 2 = 1 := by
  by_contra hn
  have he : Even n := Nat.even_iff.mpr (by omega)
  rw [he.neg_one_pow] at h
  norm_num at h

theorem parity_even (h : (-1:ℂ)^n = 1) : n % 2 = 0 := by
  by_contra hn
  rw [neg_one_pow_eq_ite,ite_eq_right (mt Nat.even_iff.mp hn)] at h
  norm_num at h

include hd hf hk hp m r v hg in
theorem probe_head (h : C.d = 1)
    (q : Probe C (C.momentLeft D f) (t.rep k) 0 a) (hn : IsNilpotent (C.momentLeft D f)) :
    ProbeValue s t ν χ F i k 0 a ↔ signBit (cell F 0 a) = 1 := by
  have hb : ¬(γ = .C ∨ γ = .M) := by
    intro h'
    rw [ordinaryGrade_root,ite_eq_left h',h] at hg
    norm_num at hg
  obtain ⟨h₁,h₂⟩ := v.inactive_bd hb k
  rw [ProbeValue,h₁,h₂,r.trivial m.source_rows (m.pure_first hd hf hk hp q),one_mul,
    v.bd hb,m.pure_grade hd hf hk hp hn q rfl,Nat.zero_div,pow_zero,one_zpow,one_mul,eq_comm]

include hd hf hk hp m r in
theorem probe_tail (hc : C.d = (-1:ℂ)^(n+1))
    (q : Probe C (C.momentLeft D f) (t.rep k) (n+1) a) :
    χ i = η i * signBit (cell E n a) := by
  apply r.probe (m.pure_probe hd hf hk hp q)
  rw [hd.d_eq,hc,pow_succ',neg_one_mul,neg_neg]

include hd hf hk hp m r v hg hn in
theorem probe_test (hz : z = sig F.unmark) (hc : C.d = (-1:ℂ)^(n+1))
    (q : Probe C (C.momentLeft D f) (t.rep k) (n+1) a) (hnz : cell F (n+1) a ≠ 0) :
    ProbeValue s t ν χ F i k (n+1) a ↔
      signBit (cell E n a) = signBit (cell (inverseTail γ w F) n a) := by
  subst z
  have hh := probe_tail r hd hf hk m hp hc q
  unfold inverseTail ProbeValue
  by_cases ht : γ = .C ∨ γ = .M
  · have ho : (n+1)%2 = 1 := parity_odd (hc.symm.trans (by
      rw [hg,ordinaryGrade_root,ite_eq_left ht]))
    have hw : ((-1:ℂ)^((n+1+1)/2)) ^ (γ.cmExponent (intPair w)) ≠ 0 := zpow_ne_zero _ (by simp)
    obtain ⟨h₁,h₂⟩ := v.inactive_cm ht i
    rw [ite_eq_left ht,cell_tail,signBit_twist _ _ _ _ ho hnz,h₁,hh,h₂,mul_one,one_mul,
      v.cm ht,q.even_grade (C.momentLeft_mem_p D hd f hf) hn ho,zpow_neg,mul_assoc,
      mul_right_inj' (char_nonzero ν k)]
    exact ⟨fun h ↦ by rw [← h,mul_inv_cancel_left₀ hw],fun h ↦ by rw [h,inv_mul_cancel_left₀ hw]⟩
  · have ho : (n+1)%2 = 0 := parity_even (hc.symm.trans (by
      rw [hg,ordinaryGrade_root,ite_eq_right ht]))
    obtain ⟨h₁,h₂⟩ := v.inactive_bd ht k
    rw [ite_eq_right ht,signBit_twist _ _ _ _ (by omega)
      (by rwa [cell_tail] : cell F.tail n a ≠ 0),cell_tail,h₁,h₂,one_mul,one_mul,hh,← mul_assoc,
      v.bd ht,m.pure_grade hd hf hk hp hn q ho]
    have hsq : ((-1:ℂ)^((n+1)/2)) ^ (bdExponent γ (sig F.unmark).1 (sig F.unmark).2) *
        ((-1:ℂ)^((n+1)/2)) ^ (bdExponent γ (sig F.unmark).1 (sig F.unmark).2) = 1 := by
      rw [← mul_zpow,neg_one_square,one_zpow]
    have hs := mul_self_eq_one_iff.mp hsq
    rcases hs with hs|hs <;> rw [hs] <;> simp [neg_eq_iff_eq_neg]

end BMSZ.ClassicalSpace.PolarOrbit
