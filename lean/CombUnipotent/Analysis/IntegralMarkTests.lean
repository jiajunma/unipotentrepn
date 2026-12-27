import CombUnipotent.Analysis.IntegralMarkValue

/-! # The coefficient test on the actual joint stabilizer -/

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

/-- The character test before using the signed combinatorial rules.
Only determinant probes on nonempty orthogonal factors are tested. -/
def ProbeSigns (s : Cover G D) (t : Cover H C) (ν : H →* ℂ)
    (χ : G → ℂ) (F : ILS) (f : V →ₗ[ℂ] W) :=
  ∀ n a, C.d = (-1:ℂ)^n → cell F n a ≠ 0 → ∀ i k, s.Matches t f i k →
    Plain C D f (s.rep i) → Probe C (C.momentLeft D f) (t.rep k) n a →
      ProbeValue s t ν χ F i k n a

include hd hf hk in
theorem partner_of_central (s : Cover G D)
    (hc : Central C (C.momentLeft D f) (t.rep k)) :
    ∃ i, s.Matches t f i k ∧ Plain C D f (s.rep i) := by
  let b := howeAction (t.rep k,(1 : W ≃ₗ[ℂ] W)) f
  have hb : b ∈ C.polarization D :=
    (C.howeAction_mem_polarization_iff D (t.compact k) D.complexK.one_mem f).mpr hf
  have he : C.momentLeft D b = C.momentLeft D f := by
    rw [show b = _ from rfl,
      C.momentLeft_howeAction D (t.compact k).1 D.isometryGroup.one_mem]
    ext x
    change t.rep k (C.momentLeft D f ((t.rep k).symm x)) = _
    rw [← hc.commute,LinearEquiv.apply_symm_apply]
  have hu : ker b = ker (C.momentLeft D b) := by
    rw [he]
    ext x
    change f ((t.rep k).symm x) = 0 ↔ C.momentLeft D f x = 0
    rw [← mem_ker,hk,mem_ker,← (t.rep k).injective.eq_iff,← hc.commute,
      LinearEquiv.apply_symm_apply,map_zero]
  obtain ⟨u,hc',hm⟩ := transitive hd hb hf hu hk he
  obtain ⟨i,rfl⟩ := s.onto _ hc'
  have h : s.Matches t f i k := by
    intro x
    have hx := hm (t.rep k x)
    change s.rep i (f ((t.rep k).symm (t.rep k x))) = _ at hx
    rwa [LinearEquiv.symm_apply_apply] at hx
  exact h.plain_partner hd hf hk

include hd hf hk hn in
theorem joint_probe (s : Cover G D) (t : Cover H C)
    (hε : C.ε = C.d) (hF : Fits C (C.momentLeft D f) F)
    (ha : a = 1 ∨ a = -1) (hc : C.d = (-1:ℂ)^n) (hs : cell F n a ≠ 0) :
    ∃ i k, s.Matches t f i k ∧ Plain C D f (s.rep i) ∧
      Probe C (C.momentLeft D f) (t.rep k) n a := by
  have h : 0 < finrank ℂ (C.kernelEndPiece (C.momentLeft D f) n a) := by
    rw [← hF _ _ ha]; exact Int.natAbs_pos.mpr hs
  obtain ⟨u,hu,hq⟩ := probe_exists hc (hε.trans hc) (C.momentLeft_mem_p D hd f hf) hn ha h
  obtain ⟨k,rfl⟩ := t.onto _ hu
  obtain ⟨i,hm,hp⟩ := partner_of_central hd hf hk s hq.toCentral
  exact ⟨i,k,hm,hp,hq⟩

include hd hf hk hn hg r v in
theorem probeSigns_iff (hε : C.ε = C.d) (hF : Fits C (C.momentLeft D f) F)
    (ht : MYD.Typed (ordinary γ) F) (hu : MYD.Typed (ordinary γ).dual E) (hz : z = sig F.unmark) :
    ProbeSigns s t ν χ F f ↔ HeadOK γ F ∧ EqualSigns E (inverseTail γ w F) := by
  rw [head_active,← hg,← active_iff hg hu (inverseTail_typed ht _)]
  have hw (n a) : cell (inverseTail γ w F) n a ≠ 0 ↔ cell F (n+1) a ≠ 0 := by
    rw [← Int.natAbs_ne_zero,inverse_width,Int.natAbs_ne_zero]
  constructor
  · intro h
    constructor
    · intro hc b hb h₀
      have hc' : C.d = (-1:ℂ)^0 := by rw [pow_zero,hc]
      obtain ⟨i,k,m,hp,hq⟩ := joint_probe hd hf hk hn s t hε hF hb hc' h₀
      exact (probe_head r v hd hf hk hg m hp hc hq hn).mp (h _ _ hc' h₀ _ _ m hp hq)
    · intro n b hb hc h₀
      have hs := (hw n b).mp h₀
      obtain ⟨i,k,m,hp,hq⟩ := joint_probe hd hf hk hn s t hε hF hb hc hs
      exact (probe_test r v hd hf hk hn hg m hp hz hc hq hs).mp (h _ _ hc hs _ _ m hp hq)
  rintro ⟨hh,hs⟩ (_|n) a hc h₀ i k m hp hq
  · rw [pow_zero] at hc
    exact (probe_head r v hd hf hk hg m hp hc hq hn).mpr (hh hc a hq.sign h₀)
  exact (probe_test r v hd hf hk hn hg m hp hz hc hq h₀).mpr
    (hs _ _ hq.sign hc ((hw _ _).mpr h₀))

end BMSZ.ClassicalSpace.PolarOrbit
