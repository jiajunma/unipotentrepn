import CombUnipotent.LeviExtension.EffectiveSplit
import CombUnipotent.LeviExtension.EffectiveAction

/-! # Recovery of the base and source over a possibly nonreduced ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X Y : Type} [CommRing S] [Algebra ℂ S]
  [Ring X] [Algebra ℂ X] [Ring Y] [Algebra ℂ Y]
  (j : X →ₗ[ℂ] Y) (a : Y) (e : G → Y ≃ₐ[ℂ] Y)

/-- The total symbol with coefficients in the effective ring or
a scalar extension of it. -/
def symbol (c : S) (u : S ⊗[ℂ] X) (g : G) :=
  act S (e g) (c • ((1 : S) ⊗ₜ[ℂ] a) + j.lTensor S u)

/-- One exponent works before applying characters of the ring. -/
theorem symbol_power (hj : ∀ x y, j (x*y) = j x * j y)
    (ha : a ^ 3 = a) (hl : ∀ x, a * j x = 0) (hr : ∀ x, j x * a = 0)
    {c d : S} (hc : d*c = 1) {u : S ⊗[ℂ] X} {n : ℕ} (hu : u ^ n = 0) (g : G) :
    d^(2*n+1) • symbol j a e c u g ^ (2*n+1) = (1 : S) ⊗ₜ[ℂ] e g a := by
  have ht : j.lTensor S u ^ (2*n+1) = 0 := by
    rw [← lift_power j hj u (Nat.succ_pos _),pow_eq_zero_of_le (by omega : n ≤ 2*n+1) hu,
      map_zero]
  have he := split_scalar (cubic_pure S ha) (lift_left j a hl u)
    (lift_right j a hr u) (even_two_mul n) ht hc
  rw [symbol,← map_pow,← act_smul,he,act_pure]

theorem source_formula (c : S) (u : S ⊗[ℂ] X) (g : G) :
    act S (e g).symm (symbol j a e c u g) - c • ((1 : S) ⊗ₜ[ℂ] a) = j.lTensor S u := by
  rw [symbol,act_inverse,add_sub_cancel_left]

variable {T : Subalgebra ℂ (G → S)} {c d : S} {u : S ⊗[ℂ] X}

theorem base_in_symbol [FiniteDimensional ℂ Y]
    (hj : ∀ x y, j (x*y) = j x * j y)
    (ha : a ^ 3 = a) (hl : ∀ x, a * j x = 0) (hr : ∀ x, j x * a = 0)
    (hc : d*c = 1) (hd : (fun _ : G ↦ d) ∈ T) (hu : IsNilpotent u)
    (ht : inside T (symbol j a e c u)) :
    inside T (fun g ↦ (1 : S) ⊗ₜ[ℂ] e g a) := by
  obtain ⟨n,hn⟩ := hu
  have h := (ht.pow (2*n+1)).scalar (T.pow_mem hd (2*n+1))
  change inside T (fun g ↦ d^(2*n+1) • symbol j a e c u g ^ (2*n+1)) at h
  simp_rw [symbol_power j a e hj ha hl hr hc hn] at h
  exact h

theorem source_in_symbol [FiniteDimensional ℂ Y]
    (hj : Function.Injective j) (hc : (fun _ : G ↦ c) ∈ T)
    (he : ∀ l : Dual ℂ Y, ∀ x, (fun g ↦ algebraMap ℂ S (l ((e g).symm x))) ∈ T)
    (ht : inside T (symbol j a e c u)) : inside T (fun _ ↦ u) := by
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have hg := (ht.act (e := fun g ↦ (e g).symm) he).sub ((inside.basic T a).scalar hc)
  simp_rw [source_formula] at hg
  have hpu : p.lTensor S (j.lTensor S u) = u := by
    clear ht hg
    have hpj (x : X) : p (j x) = x := DFunLike.congr_fun hp x
    induction u with
    | tmul => rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,hpj]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  simpa only [hpu] using hg.post p

end BMSZ.Theory.LeviExtension.Effective
