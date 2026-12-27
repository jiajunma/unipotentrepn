import CombUnipotent.Cartans.RealTorusPeriods

/-! # All characters with a specified differential on the real Cartan -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Lines Complex
variable {t s r : ℕ} {A : Type}
  {w : Axes t s r A → ℤ}

theorem cancel {x y z : Diagonal t s r A} (h : x*y = x*z) : y = z := by
  apply diagonal_ext
  intro i
  exact mul_left_cancel₀ (eval_ne x i) (congrArg (fun u ↦ eval u i) h)

theorem lift_exp (x : A → ℤˣ) (v : Tangent t s r A) :
    exponential (lift (signs t s r x * exponential v)) = exponential v := by
  have he := decomposition (signs t s r x * exponential v)
  rw [component_form] at he
  exact cancel he

variable [Fintype A]

def value (w : Axes t s r A → ℤ) (κ : ComponentChar A) (z : Diagonal t s r A) :=
  κ (component z) * exp (pairing w (lift z))

theorem value_form (hw : Periodic w) (κ : ComponentChar A)
    (x : A → ℤˣ) (v : Tangent t s r A) :
    value w κ (signs t s r x * exponential v) = κ x * exp (pairing w v) := by
  rw [value,component_form,hw.independent (lift_exp x v)]

def character (hw : Periodic w) (κ : ComponentChar A) : Diagonal t s r A →* ℂ where
  toFun := value w κ
  map_one' := by
    simpa [RealTorus.exp_zero,pairing] using value_form hw κ 1 0
  map_mul' a b := by
    obtain ⟨x,u,rfl⟩ : ∃ x u, signs t s r x * exponential u = a :=
      ⟨_,_,decomposition a⟩
    obtain ⟨y,v,rfl⟩ : ∃ y v, signs t s r y * exponential v = b :=
      ⟨_,_,decomposition b⟩
    rw [mul_mul_mul_comm,← map_mul,← RealTorus.exp_add,value_form hw,value_form hw,
      value_form hw,map_mul,pairing_add,Complex.exp_add,mul_mul_mul_comm]

theorem character_exp (hw : Periodic w) (κ : ComponentChar A) (v : Tangent t s r A) :
    character hw κ (exponential v) = exp (pairing w v) := by
  change value _ _ _ = _
  simpa using value_form hw κ 1 v

theorem character_signs (hw : Periodic w) (κ : ComponentChar A) :
    (character hw κ).comp (signs t s r) = κ := by
  apply MonoidHom.ext
  intro x
  change value _ _ _ = _
  simpa [RealTorus.exp_zero,pairing] using value_form hw κ x 0

theorem character_diff (hw : Periodic w) (κ : ComponentChar A) :
    Differential (character hw κ) w := (differential_iff _ _).mpr (character_exp hw κ)

theorem Differential.unique {χ ψ : Diagonal t s r A →* ℂ}
    (hx : Differential χ w) (hy : Differential ψ w)
    (he : χ.comp (signs t s r) = ψ.comp (signs t s r)) : χ = ψ := by
  apply MonoidHom.ext
  intro z
  have h : χ (signs t s r (component z)) = ψ (signs t s r (component z)) :=
    DFunLike.congr_fun he _
  rw [← decomposition z,map_mul,map_mul,h,(differential_iff _ _).mp hx,
    (differential_iff _ _).mp hy]

def characters (hw : Periodic w) :
    {χ : Diagonal t s r A →* ℂ // Differential χ w} ≃ ComponentChar A where
  toFun χ := χ.val.comp (signs t s r)
  invFun κ := ⟨character hw κ,character_diff hw κ⟩
  left_inv χ := Subtype.ext ((character_diff hw _).unique χ.property (character_signs hw _))
  right_inv := character_signs hw

theorem exists_character (w : Axes t s r A → ℤ) :
    (∃ χ, Differential χ w) ↔ Periodic w :=
  ⟨fun ⟨_,h⟩ ↦ h.periodic,fun h ↦ ⟨_,character_diff h 1⟩⟩

end BMSZ.Counting.RealTorus
