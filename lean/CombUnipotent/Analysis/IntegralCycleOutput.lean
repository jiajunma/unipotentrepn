import CombUnipotent.Analysis.IntegralCycleCoefficient

/-! # Recovering all the tests of an output line from the finite row list -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
variable (r : Reading s (C.momentRight D f) E η χ)
  (v : Vacuum s t γ w z η ν)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f)) (hn : IsNilpotent (C.momentLeft D f))
  (hg : C.d = ordinaryGrade (ordinary γ))
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}


variable (T : RowTests (dualCover t) (C.momentLeft D f))
  (hε : C.ε = C.d) (hF : Fits C (C.momentLeft D f) F)

include r v hd hf hk hn hg hε hF in
theorem all_probes {l : T.rows → G}
    (hl : ∀ j, s.Matches t f (l j) (T.lift j)) (hp : ∀ j, Plain C D f (s.rep (l j)))
    (hz : z = sig F.unmark) :
    testValues T ν (fun j ↦ t.vacuum (T.lift j) * s.vacuum (l j) * χ (l j)) F ↔
    ProbeSigns s t ν χ F f := by
  constructor
  · intro h n a hc h₀ i k m hu hq
    have hj : (n,a) ∈ T.rows := (T.active _).mpr
      ⟨hc,hε.trans hc,hq.sign,by rw [← hF n a hq.sign]; exact Int.natAbs_pos.mpr h₀⟩
    let j : T.rows := ⟨(n,a),hj⟩
    have ht : ProbeValue s t ν χ F (l j) (T.lift j) n a := h j
    have hq' : Probe C (C.momentLeft D f) (t.rep (T.lift j)) n a := T.probe j
    cases n with
    | zero =>
      rw [pow_zero] at hc
      exact (probe_head r v hd hf hk hg m hu hc hq hn).mpr
        ((probe_head r v hd hf hk hg (hl j) (hp j) hc hq' hn).mp ht)
    | succ n =>
      exact (probe_test r v hd hf hk hn hg m hu hz hc hq h₀).mpr
        ((probe_test r v hd hf hk hn hg (hl j) (hp j) hz hc hq' h₀).mp ht)
  intro h j
  have hj := (T.active _).mp j.prop
  have hnz : cell F j.val.1 j.val.2 ≠ 0 := Int.natAbs_pos.mp
    ((hF _ _ hj.2.2.1).symm ▸ hj.2.2.2)
  exact h _ _ hj.1 hnz _ _ (hl j) (hp j) (T.probe j)

include r v hd hf hk hn hg hε hF in
theorem output_coefficient (L : Line d (C.momentRight D f) χ)
    (hR : Fits C (C.momentLeft D f) R) (ht : MYD.Typed (ordinary γ) F)
    {l : T.rows → G} (hl : ∀ j, s.Matches t f (l j) (T.lift j))
    (hz : z = sig F.unmark) :
    (weight T ν R).value (fun j ↦ actionAt d (hl j)) F.marked =
      if HasMark d t ν F f then 1 else 0 := by
  choose l' hl' hp using fun j ↦ (hl j).plain_partner hd hf hk
  have he : (fun j x ↦ actionAt d (hl j) x) = (fun j x ↦ actionAt d (hl' j) x) :=
    funext fun j ↦ funext fun x ↦ DFunLike.congr_fun (independent d (hl j) (hl' j)) x
  rw [he]
  have h₁ (h : Nontrivial (Output d t f)) : finrank ℂ (Output d t f) = 1 :=
    (L.outputEquiv t ((L.survives_iff t).mp h)).finrank_eq.trans (Module.finrank_self ℂ)
  rw [line_coefficient T (Graded.Realizes.ordinary hg hε) hR hF ht ν
    (fun j ↦ L.action (hl' j)) h₁]
  apply if_congr _ rfl rfl
  rw [all_probes r v hd hf hk hn hg T hε hF hl' hp hz,L.hasMark_iff hd hf hk,
    L.survives_iff]
  rfl

end BMSZ.Analysis.SectionTen.Moment.Cycle
