import CombUnipotent.AC.SaturatedLayers

/-! # The copy of the zeroth layer and its transition maps -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {H : Ideal B} [H.IsTwoSided]
  {z : Parameter B} {C : Type} [CommRing C]

namespace Base
variable (p : Base z H C) [IsNoetherianRing B]


/-- Each reduction acts by any of its lifts. -/
def Action (p : Base z H C) [∀ n, Module C (z.Layer H n)] : Prop :=
  ∀ n a (x : z.Layer H n), p.reduce a • x = a • x

theorem descent : letI := p.scalars; p.Action :=
  p.acts_apply

variable [∀ n, Module C (z.Layer H n)] (h : p.Action)

def copy (p : Base z H C) (n : ℕ) : C →ₗ[C] z.Layer H n :=
  LinearMap.toSpanSingleton C _
    (z.project H n ⟨z.t^n * 1,z.in_level H n 1⟩)

include h in
theorem copy_apply (n : ℕ) (x : B) :
    p.copy n (p.reduce x) = z.project H n ⟨z.t^n * x,z.in_level H n x⟩ := by
  change p.reduce x • z.project H n _ = _
  rw [h n x,← map_smul]
  congr 1
  apply Subtype.ext
  change x * (z.t^n * 1) = z.t^n*x
  rw [mul_one,((z.central x).pow_left n).eq]

include h in
theorem copy_injective (n : ℕ) : Function.Injective (p.copy n) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro c hc
  obtain ⟨x,rfl⟩ := p.onto c
  change p.copy n (p.reduce x) = 0 at hc
  rw [p.copy_apply h,z.project_zero H] at hc
  exact (p.kernel x).mp ((z.shifted_pow H n 1 x).mp hc)

/-- The parameter shift with the descended scalar structure. -/
def transition (n : ℕ) : z.Layer H n →ₗ[C] z.Layer H (n+1) where
  toFun := z.shift H n
  map_add' := map_add _
  map_smul' := by
    intro c x
    obtain ⟨b,rfl⟩ := p.onto c
    change z.shift H n (p.reduce b • x) = p.reduce b • z.shift H n x
    rw [h n b,h (n+1) b,map_smul]

theorem transition_copy (n : ℕ) (a : C) :
    p.transition h n (p.copy n a) = p.copy (n+1) a := by
  obtain ⟨b,rfl⟩ := p.onto a
  rw [p.copy_apply h,p.copy_apply h]
  change z.shift H n _ = _
  rw [z.shift_apply H]
  congr 1
  apply Subtype.ext
  change z.t * (z.t^n * b) = z.t^(n+1) * b
  rw [pow_succ',mul_assoc]

include h in
theorem multiple {n : ℕ} {x : z.level H n} {b : B}
    (hb : b*x.val ∈ z.power n) :
    ∃ c, p.copy n c = p.reduce b • z.project H n x := by
  obtain ⟨u,hu⟩ := hb
  refine ⟨p.reduce u,?_⟩
  rw [p.copy_apply h,h n b,← map_smul]
  exact congrArg (z.project H n) (Subtype.ext hu)

end Base

end BMSZ.AC.Saturation
