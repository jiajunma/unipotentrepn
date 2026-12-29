import CombUnipotent.Annihilator.CentralLine
import CombUnipotent.Annihilator.PositiveHeight

/-! # A coroot nonnegative on the remaining positive roots -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


open LieModule

theorem annihilates {α : B.Weight} {x y : D.L} (ha : α ≠ 0)
    (hx : B.HasRoot α x) {β : B.Weight} (hy : B.HasRoot β y)
    {c : ℂ} (he : ⁅x,y⁆ = c • y) : ⁅x,y⁆ = 0 := by
  obtain ⟨Z,hZ⟩ := Function.ne_iff.mp (show (⇑α : B.h → ℂ) ≠ 0 from
    fun e ↦ ha (LinearMap.ext fun Y ↦ congrFun e Y))
  change α Z ≠ 0 at hZ
  have h := leibniz_lie Z.val x y
  rw [hx.2 Z,hy.2 Z,smul_lie,lie_smul,he,lie_smul,hy.2 Z,
    smul_comm c (β Z)] at h
  exact he.trans ((smul_eq_zero.mp (add_right_cancel (h.symm.trans (zero_add _).symm))).resolve_left hZ)

theorem chamber_step (H : B.h) (a : R.positive) (hz : a.val H = 0) :
    ∃ b : R.positive, b.val H = 0 ∧
      ∀ c : R.positive, c.val H = 0 → 0 ≤ (c.val (R.coroot b.val)).re := by
  obtain ⟨β,hβ,h0,e,he,hline⟩ := B.fixed_positive ((R.complete _).mp a.prop) hz
  let b : R.positive := ⟨β,(R.complete _).mpr hβ⟩
  refine ⟨b,h0,fun c hc ↦ ?_⟩
  obtain ⟨y,f,hy,hf,t⟩ := R.triple b
  obtain ⟨k,hk⟩ := R.root_line b he hy
  obtain ⟨ha,x,hx,hx'⟩ := (R.complete _).mp c.prop
  obtain ⟨s,hs⟩ := hline x ⟨hx,by rw [hx'.2 H,hc,zero_smul]⟩
  have hz' := annihilates ha hx' he hs
  have hp : t.HasPrimitiveVectorWith x (c.val (R.coroot b.val)) :=
    ⟨hx'.1,hx'.2 _,by rw [hk,smul_lie,← lie_skew,hz',neg_zero,smul_zero]⟩
  obtain ⟨m,hm⟩ := hp.exists_nat
  rw [hm,Complex.natCast_re]
  exact Nat.cast_nonneg _

end Flag.Roots
end BMSZ.Counting.Continuation.AV
