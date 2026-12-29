import CombUnipotent.AC.LayerCopy

/-! # No boundary torsion and regular scalars on every layer -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {H : Ideal B} [H.IsTwoSided]
  {z : Parameter B} {C : Type} [CommRing C]


theorem letter_pow {L : Ideal B} {a : B} (ha : a ∈ H) {x : B} {m : ℕ}
    (hx : x ∈ words H L m) : a^m*x ∈ L := by
  induction m generalizing x with
  | zero => rw [pow_zero,one_mul]; exact hx
  | succ m ih =>
    rw [pow_succ,mul_assoc]
    exact ih ((words_succ H L m x).mp hx a ha)

namespace Base

variable [IsNoetherianRing B] (p : Base z H C)
  [∀ n, Module C (z.Layer H n)] (h : p.Action)

include h

theorem no_boundary (n : ℕ) {y : z.Layer H n}
    (hy : ∀ a ∈ H, p.reduce a • y = 0) : y = 0 := by
  obtain ⟨x,rfl⟩ := z.project_surjective H n y
  rw [z.project_zero H]
  apply of_step_sat
  intro a ha
  have u := hy a ha
  rw [h n a,← map_smul,z.project_zero H] at u
  exact u

/-- At level n both powers can be chosen once for all elements of the layer. -/
theorem uniform_copy (n : ℕ) :
    ∃ m : ℕ, ∀ a ∈ H, ∀ y : z.Layer H n, ∃ c, p.copy n c = p.reduce a ^ m • y := by
  obtain ⟨m,hm⟩ := uniform H (z.power n)
  refine ⟨m,fun a ha y ↦ ?_⟩
  obtain ⟨x,rfl⟩ := z.project_surjective H n y
  rw [← map_pow]
  apply p.multiple h
  apply letter_pow ha
  rw [← hm]
  exact x.property

/-- Regularity on the zeroth layer implies regularity on all the layers.
The backwards induction takes place after reduction, where scalars commute. -/
theorem regular (n : ℕ) (c : C) (hc : Function.Injective fun u : C ↦ c*u)
    {y : z.Layer H n} (hy : c • y = 0) : y = 0 := by
  obtain ⟨x,rfl⟩ := z.project_surjective H n y
  let P (b : B) := ∀ hb : b ∈ z.level H n,
    c • z.project H n ⟨b,hb⟩ = 0 → z.project H n ⟨b,hb⟩ = 0
  suffices P x.val from this x.property hy
  refine sat_induction H (z.power n) P ?_ ?_ x.property
  · rintro _ ⟨a,rfl⟩ ha e
    rw [← p.copy_apply h,← map_smul] at e
    have hca : c * p.reduce a = 0 := p.copy_injective h n (e.trans (map_zero _).symm)
    have h0 : p.reduce a = 0 := hc (hca.trans (mul_zero _).symm)
    rw [← p.copy_apply h,h0,map_zero]
  intro b ih hb e
  apply p.no_boundary h
  intro a ha
  rw [h n a,← map_smul]
  apply ih a ha ((z.level H n).mul_mem_left a hb)
  change c • z.project H n (a • (⟨b,hb⟩ : z.level H n)) = 0
  rw [map_smul,← h n a,smul_comm,e,smul_zero]

end Base

end BMSZ.AC.Saturation
