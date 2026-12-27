import CombUnipotent.Cartans.RealParameterSpRays

/-! # Genuine and ordinary characters on the full Cartan -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

def central (m : Bool) (χ : Torus t k A →* ℂ) : Prop :=
  χ (deck t k A) = (-1:ℂ) ^ m.toNat

def extend (m : Bool) (χ : Base t k A →* ℂ) : Torus t k A →* ℂ :=
  phase t k A ^ m.toNat * χ.comp (project t k A)

theorem extend_apply (m : Bool) (χ : Base t k A →* ℂ) (z : Torus t k A) :
    extend m χ z = (phase t k A z) ^ m.toNat * χ (project t k A z) := rfl

theorem extend_central (m : Bool) (χ : Base t k A →* ℂ) : central m (extend m χ) := by
  rw [central,extend_apply]
  change (-1:ℂ) ^ m.toNat * χ 1 = _
  rw [map_one,mul_one]

variable {m : Bool} {χ : Torus t k A →* ℂ}

def strip (m : Bool) (χ : Torus t k A →* ℂ) : Torus t k A →* ℂ where
  toFun z := χ z / phase t k A z ^ m.toNat
  map_one' := by simp
  map_mul' x y := by rw [map_mul,map_mul,mul_pow,mul_div_mul_comm]

theorem strip_fiber (h : central m χ) {x y : Torus t k A}
    (he : project t k A x = project t k A y) : strip m χ x = strip m χ y := by
  rcases fiber he with rfl|rfl
  · rfl
  rw [map_mul]
  have hd : strip m χ (deck t k A) = 1 := by
    change χ _ / ((-1:ℂ) ^ m.toNat) = 1
    rw [show χ (deck t k A) = _ from h,div_self (by simp)]
  rw [hd,one_mul]

def descend (h : central m χ) : Base t k A →* ℂ where
  toFun x := strip m χ (sectionOf x)
  map_one' := (strip_fiber h (x := sectionOf 1) (y := 1) rfl).trans (map_one _)
  map_mul' x y := (strip_fiber h (x := sectionOf (x*y))
    (y := sectionOf x * sectionOf y) rfl).trans (map_mul _ _ _)

theorem descend_project (h : central m χ) (z : Torus t k A) :
    descend h (project t k A z) = χ z / phase t k A z ^ m.toNat :=
  strip_fiber h (x := sectionOf (project t k A z)) (y := z) rfl

theorem extend_descend (h : central m χ) : extend m (descend h) = χ := by
  apply MonoidHom.ext
  intro z
  rw [extend_apply,descend_project,mul_div_cancel₀ _ (pow_ne_zero _ (phase_ne _))]

theorem extend_injective (m : Bool) : Function.Injective (extend (t := t) (k := k) (A := A) m) := by
  intro χ ψ he
  apply MonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := surjective z
  have h := DFunLike.congr_fun he x
  rw [extend_apply,extend_apply] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (phase_ne _)) h

end BMSZ.Counting.CartanSp.Meta
