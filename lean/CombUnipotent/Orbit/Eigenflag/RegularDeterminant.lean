import CombUnipotent.Orbit.Eigenflag.RegularInverse

/-! # Regularity of finite products and determinants -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {σ τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {x : σ → R} {f g : E → ℂ} {b c : R}

theorem regular.constant (e : E ≃ₗ[ℂ] (σ → ℂ)) (d : ℂ) :
    regular e (fun _ ↦ d) := rational_value.constant e (0 : σ → ℂ) d

theorem regular.add (h : regular e f) (k : regular e g) :
    regular e (fun y ↦ f y + g y) := rational_value.add h k

theorem regular.sub (h : regular e f) (k : regular e g) :
    regular e (fun y ↦ f y - g y) := rational_value.sub h k

theorem regular.neg (h : regular e f) : regular e (fun y ↦ -f y) := by
  simpa only [zero_sub] using (regular.constant e 0).sub h

theorem regular.mul (h : regular e f) (k : regular e g) :
    regular e (fun y ↦ f y * g y) := rational_value.mul h k

theorem regular.sum {ι : Type*} [Fintype ι] {F : ι → E → ℂ} (h : ∀ i, regular e (F i)) :
    regular e (fun y ↦ ∑ i, F i y) :=
  rational_value.sum (x := (0 : σ → ℂ)) (z := fun i ↦ F i 0) h

theorem regular.prod {ι : Type*} [Fintype ι] {F : ι → E → ℂ} (h : ∀ i, regular e (F i)) :
    regular e (fun y ↦ ∏ i, F i y) := by
  classical
  suffices ∀ s : Finset ι, regular e (fun y ↦ ∏ i ∈ s, F i y) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using regular.constant e 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem regular.det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℂ}
    (h : ∀ i j, regular e (fun y ↦ M y i j)) : regular e (fun y ↦ (M y).det) := by
  simp only [Matrix.det_apply]
  apply regular.sum
  intro p
  have hm := regular.prod (fun i ↦ h (p i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hp|hp
  · simpa only [hp,one_smul] using hm
  · simpa only [hp,Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul] using hm.neg

end BMSZ.Orbit.Eigenflag
