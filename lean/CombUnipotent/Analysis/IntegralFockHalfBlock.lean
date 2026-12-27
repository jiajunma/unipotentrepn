import CombUnipotent.Analysis.IntegralFockProductIdentity
import CombUnipotent.Analysis.IntegralFockAdjoint

/-! # The invertible annihilation block of an arbitrary real classical motion -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
open Module Symplectic OrthogonalSum Heisenberg

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

def block (g : C.realGroup) : End ℂ E :=
  plus C + (minus C).comp (g.val.toLinearMap.comp (minus C))

theorem block_apply (g : C.realGroup) (x : E) :
    block g x = plus C x + minus C (g.val (minus C x)) := rfl

theorem plus_block (g : C.realGroup) (x : E) : plus C (block g x) = plus C x := by
  rw [block_apply,map_add,plus_fixed _ (S_plus ..),plus_kills _ (S_minus ..),add_zero]

theorem plus_of_minus_zero {x : E} (hx : minus C x = 0) : C.S x = x := by
  have h := plus_add_minus C x
  rw [hx,add_zero] at h
  simpa only [h] using S_plus C x

theorem minus_of_plus_zero {x : E} (hx : plus C x = 0) : C.S x = -x := by
  have h := plus_add_minus C x
  rw [hx,zero_add] at h
  simpa only [h] using S_minus C x

theorem injective (g : C.realGroup) : Function.Injective (block g) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  change block g x = 0 at hx
  change x = 0
  have hp : plus C x = 0 := by rw [← plus_block g x,hx,map_zero]
  have he := minus_of_plus_zero hp
  rw [block_apply,hp,zero_add,minus_fixed _ he] at hx
  have he' := plus_of_minus_zero hx
  have hh : C.h (g.val x) (g.val x) = - C.h x x := by
    rw [ClassicalSpace.h,ClassicalSpace.h,C.L_eq_phase_S,C.L_eq_phase_S x,he,he',g.property.2,
      smul_neg,map_neg,LinearMap.neg_apply,neg_neg,LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_left,g.property.1]
  by_contra hn
  have h := C.h_pos ((map_ne_zero_iff _ g.val.injective).mpr hn)
  rw [hh,Complex.neg_re] at h
  linarith [C.h_pos hn]

variable [FiniteDimensional ℂ E]

def equiv (g : C.realGroup) : E ≃ₗ[ℂ] E := LinearEquiv.ofInjectiveEndo _ (injective g)

theorem det_ne_zero (g : C.realGroup) : LinearMap.det (block g) ≠ 0 :=
  (equiv g).isUnit_det'.ne_zero

def read (g : C.realGroup) : End ℂ E :=
  (equiv g).symm.toLinearMap.comp ((minus C).comp g.val.toLinearMap)

theorem block_read (g : C.realGroup) (x : E) :
    block g (read g x) = minus C (g.val x) :=
  (equiv g).apply_symm_apply _

theorem read_minus (g : C.realGroup) (x : E) : C.S (read g x) = -read g x := by
  apply minus_of_plus_zero
  rw [← plus_block g,block_read,plus_kills _ (S_minus ..)]

theorem residue (g : C.realGroup) (x : E) :
    C.S (g.val (x - read g x)) = g.val (x - read g x) := by
  apply plus_of_minus_zero
  have h := block_read g x
  rw [block_apply,plus_kills _ (read_minus ..),zero_add,minus_fixed _ (read_minus ..)] at h
  rw [map_sub,map_sub,h,sub_self]

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
