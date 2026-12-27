import CombUnipotent.Cartans.RealParameterSpFactor

/-! # The double cover of the entire Cartan and its deck involution -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

def cover (t k : ℕ) (A : Type) [Fintype A] : Submonoid (Base t k A × ℂ) where
  carrier := {x | x.2 * x.2 = factor t k A x.1}
  one_mem' := by change 1 * (1:ℂ) = factor t k A 1; rw [map_one,one_mul]
  mul_mem' {x y} hx hy := by
    change x.2 * y.2 * (x.2 * y.2) = factor t k A (x.1*y.1)
    rw [mul_mul_mul_comm,map_mul,show x.2*x.2 = _ from hx,show y.2*y.2 = _ from hy]

abbrev Torus (t k : ℕ) (A : Type) [Fintype A] := ↥(cover t k A)

def project (t k : ℕ) (A : Type) [Fintype A] : Torus t k A →* Base t k A :=
  (MonoidHom.fst _ _).comp (cover t k A).subtype

def phase (t k : ℕ) (A : Type) [Fintype A] : Torus t k A →* ℂ :=
  (MonoidHom.snd _ _).comp (cover t k A).subtype

theorem phase_sq (x : Torus t k A) :
    phase t k A x * phase t k A x = factor t k A (project t k A x) := x.property

theorem phase_ne (x : Torus t k A) : phase t k A x ≠ 0 := by
  intro h
  have he := phase_sq x
  rw [h,mul_zero] at he
  exact factor_ne _ he.symm

def deck (t k : ℕ) (A : Type) [Fintype A] : Torus t k A :=
  ⟨(1,-1),show (-1:ℂ) * -1 = factor t k A 1 by simp⟩

theorem deck_ne : deck t k A ≠ 1 := by
  intro h
  have he := congrArg (phase t k A) h
  change (-1:ℂ) = 1 at he
  norm_num at he

theorem fiber {x y : Torus t k A} (h : project t k A x = project t k A y) :
    x = y ∨ x = deck t k A * y := by
  have he := phase_sq x
  rw [h,← phase_sq y] at he
  rcases mul_self_eq_mul_self_iff.mp he with he|he
  · exact .inl (Subtype.ext (Prod.ext h he))
  · right
    apply Subtype.ext
    apply Prod.ext
    · change project t k A x = 1 * project t k A y
      rw [h,one_mul]
    · change phase t k A x = (-1:ℂ) * phase t k A y
      rw [he,neg_one_mul]

def sectionOf (z : Base t k A) : Torus t k A :=
  ⟨(z,Complex.exp (Complex.log (factor t k A z) / 2)),by
    let u := factor t k A z
    change Complex.exp (Complex.log u / 2) * Complex.exp (Complex.log u / 2) = u
    rw [← Complex.exp_add,add_halves,Complex.exp_log (factor_ne z)]⟩

theorem surjective : Function.Surjective (project t k A) := fun z ↦ ⟨sectionOf z,rfl⟩

end BMSZ.Counting.CartanSp.Meta
