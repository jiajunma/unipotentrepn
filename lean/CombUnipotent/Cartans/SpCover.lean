import CombUnipotent.Cartans.BSplit

/-! # Genuine component characters on the split metaplectic Cartan -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

/-! The restriction of the determinant square-root cover to diagonal signs. -/
namespace Cover

variable {A : Type} [Fintype A]

def determinant (A : Type) [Fintype A] : (A → ℤˣ) →* ℂ where
  toFun u := ((∏ i, u i).val : ℂ)
  map_one' := by simp
  map_mul' x y := by simp [prod_mul_distrib]

private def phaseRaw (A : Type) : (A → ℤˣ) × ℂˣ →* ℂ :=
  (Units.coeHom ℂ).comp (MonoidHom.snd _ _)

def group (A : Type) [Fintype A] : Subgroup ((A → ℤˣ) × ℂˣ) :=
  (phaseRaw A * phaseRaw A).eqLocus ((determinant A).comp (MonoidHom.fst _ _))

def project (A : Type) [Fintype A] : group A →* (A → ℤˣ) :=
  (MonoidHom.fst _ _).comp (group A).subtype

def phase (A : Type) [Fintype A] : group A →* ℂ :=
  (phaseRaw A).comp (group A).subtype

theorem phase_sq (x : group A) : phase A x * phase A x = determinant A (project A x) :=
  x.property

theorem phase_ne (x : group A) : phase A x ≠ 0 := x.val.2.ne_zero

def deck (A : Type) [Fintype A] : group A :=
  ⟨(1,-1),show (-1:ℂ) * -1 = determinant A 1 by simp⟩

private def root (x : ℤˣ) : ℂˣ :=
  if x = 1 then 1 else Units.mkOfMulEqOne Complex.I (-Complex.I) (by simp)

private theorem root_sq (x : ℤˣ) : (root x).val * (root x).val = (x.val : ℂ) := by
  rcases Int.units_eq_one_or x with rfl|rfl <;> norm_num [root,Complex.I_mul_I]

def lift (u : A → ℤˣ) : group A := ⟨(u,root (∏ i, u i)),root_sq _⟩

theorem fiber {x y : group A} (h : project A x = project A y) :
    x = y ∨ x = deck A * y := by
  have he := phase_sq x
  rw [h,← phase_sq y] at he
  rcases mul_self_eq_mul_self_iff.mp he with he|he
  · exact Or.inl (Subtype.ext (Prod.ext h (Units.ext he)))
  · right
    apply Subtype.ext
    apply Prod.ext
    · change project A x = 1 * project A y
      rw [h,one_mul]
    · apply Units.ext
      change phase A x = (-1:ℂ) * phase A y
      rw [he,neg_one_mul]

abbrev Genuine (A : Type) [Fintype A] := {χ : group A →* ℂ // χ (deck A) = -1}

def extend (m : ComponentChar A) : Genuine A :=
  ⟨phase A * m.comp (project A),by change (-1:ℂ) * m 1 = -1; simp⟩

def untwist (χ : Genuine A) : group A →* ℂ :=
  χ.val * (phase A).comp invMonoidHom

theorem untwist_apply (χ : Genuine A) (x : group A) :
    untwist χ x = χ.val x * (phase A x)⁻¹ := by
  change χ.val x * phase A x⁻¹ = _
  change χ.val x * (x.val.2⁻¹).val = _
  rw [Units.val_inv_eq_inv_val]
  rfl

theorem untwist_fiber (χ : Genuine A) {x y : group A} (h : project A x = project A y) :
    untwist χ x = untwist χ y := by
  have hd : untwist χ (deck A) = 1 := by
    rw [untwist_apply,χ.property]
    change (-1:ℂ) * (-1)⁻¹ = 1
    norm_num
  rcases fiber h with rfl|rfl
  · rfl
  · rw [map_mul,hd,one_mul]

def descend (χ : Genuine A) : ComponentChar A where
  toFun u := untwist χ (lift u)
  map_one' := (untwist_fiber χ (x := lift 1) (y := 1) rfl).trans (map_one _)
  map_mul' u v := (untwist_fiber χ (x := lift (u*v)) (y := lift u * lift v) rfl).trans
    (map_mul _ _ _)

def components (A : Type) [Fintype A] : ComponentChar A ≃ Genuine A where
  toFun := extend
  invFun := descend
  left_inv m := by
    apply MonoidHom.ext
    intro u
    change untwist (extend m) (lift u) = _
    rw [untwist_apply]
    change phase A (lift u) * m u * (phase A (lift u))⁻¹ = _
    rw [mul_comm _ (m u),mul_assoc,mul_inv_cancel₀ (phase_ne _),mul_one]
  right_inv χ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    change phase A x * untwist χ (lift (project A x)) = _
    rw [untwist_fiber χ (x := lift (project A x)) (y := x) rfl,untwist_apply,
      mul_left_comm,mul_inv_cancel₀ (phase_ne _),mul_one]

end Cover

end BMSZ.Counting.CartanSp
