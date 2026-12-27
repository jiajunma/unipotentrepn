import CombUnipotent.Analysis.IntegralMarkWeight

/-! # The signed descent and both ordinary coefficient rules -/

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

theorem value_width (E : ILS) (n : ℕ) :
    value E.unmark n = ((cell E n 1).natAbs, (cell E n (-1)).natAbs) := by
  change E.signedRows n = _
  simp [signedRows_eq,cell,show (-1:ℂ) ≠ 1 by norm_num]

theorem value_head (E : SYD) : value E 0 = SYD.hd E := by cases E <;> rfl

include hd hf hk in
theorem signed_descent (hE : Fits D (C.momentRight D f) E)
    (hF : Fits C (C.momentLeft D f) F) : Descends F.unmark E.unmark := by
  let p : Signs := (finrank ℂ (removed C D f 1),finrank ℂ (removed C D f (-1)))
  have hh : SYD.hd E.unmark = value F.unmark 1 + p := by
    rw [← value_head,value_width,value_width,hE.width hF hd hf hk 0 (.inl rfl),
      hE.width hF hd hf hk 0 (.inr rfl)]
    rfl
  apply CutTail.descends (a := p)
  refine ⟨?_,point_eq.mpr ?_⟩
  · rw [hh]
    exact le_of_add (add_comm _ _)
  rintro (_|n)
  · rw [← value_succ,value_head,remove,hd_cons,hh]
    exact Prod.ext (Nat.add_sub_cancel _ _).symm (Nat.add_sub_cancel _ _).symm
  rw [← value_succ,remove,value_succ (_ :: _),List.tail_cons,← value_succ,
    value_width,value_width,hE.width hF hd hf hk (n+1) (.inl rfl),
    hE.width hF hd hf hk (n+1) (.inr rfl)]
  simp

/-- The single weight to be checked by the infinitesimal calculation. -/
def DeletedWeight (r : Reading s (C.momentRight D f) E η χ) (γ : RootType) (z : Signs) :=
  D.d = -1 → 0 < finrank ℂ (removed C D f 1) →
    bdExponent γ z.1 z.2 + r.power 0 1 - r.power 0 (-1) = 0

include hd hf hk hg v r in
theorem survives_iff (hε : C.ε = C.d) (hu : MYD.Typed (ordinary γ).dual E)
    (hwt : DeletedWeight (f := f) r γ z) :
    Survives s f χ ↔ PositiveDeletion C D f E := by
  by_cases hc : γ = .C ∨ γ = .M
  · have hD : D.d = 1 := by rw [hd.d_eq,hg,ordinaryGrade_root,ite_eq_left hc,neg_neg]
    exact survives_cm r v hc hd hf hk hD (by rw [hd.ε_eq,hε,← hd.d_eq,hD])
  have hD : D.d = -1 := by rw [hd.d_eq,hg,ordinaryGrade_root,ite_eq_right hc]
  refine iff_of_true (survives_bd r v hd hf hk hD hc (hwt hD)) ?_
  intro b _ _
  exact typed_inactive hu 0 (by rw [ordinaryGrade_dual,← hg,← hd.d_eq,hD]; norm_num) b

def ReadAt (s : Cover G D) (t : Cover H C) (ν : H →* ℂ) (χ : G → ℂ) (F : ILS)
    (f : V →ₗ[ℂ] W) := Survives s f χ ∧ ProbeSigns s t ν χ F f

include hd hf hk hn hg r v in
theorem readAt_iff (hε : C.ε = C.d) (hE : Fits D (C.momentRight D f) E)
    (hF : Fits C (C.momentLeft D f) F) (ht : MYD.Typed (ordinary γ) F)
    (hu : MYD.Typed (ordinary γ).dual E) (hz : z = sig F.unmark)
    (hwt : DeletedWeight (f := f) r γ z) :
    ReadAt s t ν χ F f ↔ Descends F.unmark E.unmark ∧ Theta.Compatible γ w E F := by
  rw [ReadAt,survives_iff r v hd hf hk hg hε hu hwt,
    probeSigns_iff r v hd hf hk hn hg hε hF ht hu hz,and_iff_right (signed_descent hd hf hk hE hF),
    hE.compatible hF hd hf hk,and_left_comm]

end BMSZ.ClassicalSpace.PolarOrbit
