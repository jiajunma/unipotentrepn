import CombUnipotent.Theory.TypeAPacketLevi

/-! # The range and kernel of the lifted unitary Levi projection -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open Covariant.Signature GoodUnitary

namespace Witt.Chart
variable {b : DualPart} {pq rs : Signs} {cv : Bool} (D : Chart b pq rs)
  {G H : Type} [Group G] [Group H]
  (e : G ≃* group (cv,pq)) (f : H ≃* group (cv,rs))

theorem projection_smaller (q : D.lifted e) :
    Opposition.forget _ (D.smaller e q) = D.residual (D.under e q) :=
  group_ext rfl ((Opposition.plain_phase _).trans
    (Opposition.plain_phase (g := (cv,rs)) _).symm)

theorem lift_pair (q₀ : D.Q) (h : H) (hh : Opposition.project f h = D.residual q₀) :
    ∃ q : D.lifted e, D.under e q = q₀ ∧ D.levi e f q = (D.linear q₀,h) := by
  let z := phaseGL cv b (D.linear q₀) * (f h).val.2
  have hz : Phase (cv,pq) (projection (false,pq) q₀.val) z := by
    have ht := phase_eq (f h)
    have he : projection _ (f h) = projection _ (D.residual q₀) :=
      congrArg (projection (false,rs)) hh
    cases cv with
    | false =>
      change (phaseGL false b (D.linear q₀) : ℂ) * scalar _ (f h) = 1
      change scalar _ (f h) = 1 at ht
      simp [phaseGL,ht]
    | true =>
      change scalar _ (f h) ^ 2 = _ at ht
      change ((angular b (D.linear q₀) : ℂ) * scalar _ (f h)) ^ 2 = _
      rw [mul_pow,ht,he,D.determinant]
  let x : group (cv,pq) := ⟨(q₀.val.val.1,z),form_preserved q₀.val,hz⟩
  have hx : Opposition.project e (e.symm x) = q₀.val := by
    change Opposition.forget _ (e (e.symm x)) = _
    rw [e.apply_symm_apply]
    exact group_ext rfl ((Opposition.plain_phase _).trans
      (Opposition.plain_phase (g := (cv,pq)) _).symm)
  let q : D.lifted e := ⟨e.symm x,show Opposition.project e (e.symm x) ∈ D.Q from hx.symm ▸ q₀.prop⟩
  have hq : D.under e q = q₀ := Subtype.ext hx
  have hs : D.smaller e q = f h := by
    apply Opposition.phase_injective
    · rw [projection_smaller,hq]
      exact hh.symm
    · change (D.smallPhase e q : ℂ) = _
      rw [phase_formula,hq]
      change scalar _ (e (e.symm x)) / _ = _
      rw [e.apply_symm_apply]
      exact mul_div_cancel_left₀ _ (Units.ne_zero _)
  exact ⟨q,hq,by rw [levi_apply,hq,hs,f.symm_apply_apply]⟩

theorem onto (h : Function.Surjective (D.linear.prod D.residual)) :
    Function.Surjective (D.levi e f) := by
  rintro ⟨a,y⟩
  obtain ⟨w,hw⟩ := h (a,Opposition.project f y)
  obtain ⟨q,_,hq⟩ := D.lift_pair e f w y (congrArg Prod.snd hw).symm
  have ha : D.linear w = a := congrArg Prod.fst hw
  exact ⟨q,by rw [hq,ha]⟩

theorem kernel (q : D.lifted e) :
    D.levi e f q = 1 ↔
      (D.linear.prod D.residual) (D.under e q) = 1 ∧ scalar _ (e q.val) = 1 := by
  rw [levi_apply]
  have he (hl : D.linear (D.under e q) = 1) :
      scalar _ (D.smaller e q) = scalar _ (e q.val) := by
    change (D.smallPhase e q : ℂ) = _
    rw [phase_formula,hl,map_one,Units.val_one,div_one]
  constructor
  · intro h
    have hl : D.linear (D.under e q) = 1 := congrArg Prod.fst h
    have hs : D.smaller e q = 1 := by
      have h' : f.symm (D.smaller e q) = 1 := congrArg Prod.snd h
      rw [← f.symm.map_one] at h'
      exact f.symm.injective h'
    have hp := D.projection_smaller e q
    rw [hs,map_one] at hp
    exact ⟨Prod.ext hl hp.symm,(he hl).symm.trans (by rw [hs,map_one])⟩
  · rintro ⟨h,hz⟩
    have hl : D.linear (D.under e q) = 1 := congrArg Prod.fst h
    have hr : D.residual (D.under e q) = 1 := congrArg Prod.snd h
    have hs : D.smaller e q = 1 := by
      apply Opposition.phase_injective
      · rw [projection_smaller,hr,map_one]
      · rw [he hl,hz,map_one]
    rw [hs,hl,map_one]
    rfl

end Witt.Chart

end BMSZ.Theory.TypeAPacket
