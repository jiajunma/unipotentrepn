import CombUnipotent.Symmetric.MarkedCoordinateEquiv

/-! # The Lie algebra, exponential and doubled differential on numbered eigenlines -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Finset Sum Wreath.TypeD.Lines RealTorus
open scoped Classical ComplexConjugate

variable {n t s r : ℕ} {A : Type}

def motions (x : Marked n) (u : Bool) : Submodule ℝ (Fin n → ℂ) where
  carrier := {v | x.realForm u Neg.neg v}
  zero_mem' := by simp [realForm]
  add_mem' {v w} hv hw := by
    intro i
    rw [Pi.add_apply, Pi.add_apply, hv i, hw i, map_add]
    cases u <;> simp [add_comm]
  smul_mem' a v hv := by
    intro i
    rw [Pi.smul_apply, Pi.smul_apply, hv i]
    cases u <;> simp [Algebra.smul_def]

variable {x : Marked n} {u : Bool}

def ray (v : x.motions u) : x.torus u :=
  ⟨fun i ↦ Units.mk0 (Complex.exp (v.val i)) (Complex.exp_ne_zero _), by
    intro i
    change Complex.exp (v.val (x.partner i)) =
      if u then (conj (Complex.exp (v.val i)))⁻¹ else conj (Complex.exp (v.val i))
    rw [v.property i]
    cases u <;> simp [Complex.exp_neg, Complex.exp_conj]⟩

theorem values_ray (v : x.motions u) (i : Fin n) :
    values (ray v) i = Complex.exp (v.val i) := rfl

def derivative (w : Fin n → ℤ) (v : x.motions u) : ℂ :=
  ∑ i, (w i : ℂ) / 2 * v.val i

def HasWeight (χ : x.torus u →* ℂ) (w : Fin n → ℤ) : Prop :=
  ∀ v : x.motions u, HasDerivAt (fun a : ℝ ↦ χ (ray (a • v))) (derivative w v) 0

namespace Layout

variable (e : x.Layout u t s r A)

def velocity : Tangent t s r A ≃ₗ[ℝ] x.motions u where
  toFun v := ⟨e.onLetters Neg.neg v.val, by
    change x.realForm u Neg.neg _
    rw [e.form_iff Neg.neg neg_neg (map_neg _), e.onAxes_onLetters Neg.neg neg_neg]
    exact v.property⟩
  invFun v := ⟨e.onAxes Neg.neg v.val, (e.form_iff Neg.neg neg_neg (map_neg _) _).mp v.property⟩
  left_inv v := Subtype.ext (e.onAxes_onLetters Neg.neg neg_neg v.val)
  right_inv v := Subtype.ext (e.onLetters_onAxes Neg.neg neg_neg v.val)
  map_add' v w := by
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_add, Pi.add_apply, onLetters, toggle]
    split <;> simp [add_comm]
  map_smul' a v := by
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, onLetters, toggle, RingHom.id_apply]
    split <;> simp

theorem velocity_apply (v : Tangent t s r A) (j : Axes t s r A) :
    (e.velocity v).val (e.letter j) = toggle Neg.neg (dual u j) (v.val j) :=
  e.onLetters_apply _ _ _

theorem coordinate_exp (v : Tangent t s r A) :
    e.coordinateEquiv (exponential v) = ray (e.velocity v) := by
  apply torus_ext
  intro i
  obtain ⟨j, rfl⟩ := e.letter.surjective i
  rw [coordinate_apply, values_ray, eval_exp, velocity_apply]
  cases dual u j <;> simp [toggle, Complex.exp_neg]

variable [Fintype A]

theorem pairing_eq (w : Fin n → ℤ) (v : Tangent t s r A) :
    pairing (e.weight w) v = derivative w (e.velocity v) := by
  unfold pairing derivative
  rw [← e.letter.sum_comp (fun i ↦ (w i : ℂ) / 2 * (e.velocity v).val i)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [weight_apply, velocity_apply]
  cases dual u j <;> simp [toggle, changeSign, neg_div]

theorem differential_iff (χ : x.torus u →* ℂ) (w : Fin n → ℤ) :
    Differential (χ.comp e.coordinateEquiv.toMonoidHom) (e.weight w) ↔ HasWeight χ w := by
  unfold Differential HasWeight
  rw [e.velocity.surjective.forall]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coordinate_exp, map_smul, pairing_eq]

end Layout

end BMSZ.Counting.Symmetric.Marked
