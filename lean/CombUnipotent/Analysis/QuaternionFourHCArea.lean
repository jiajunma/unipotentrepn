import CombUnipotent.Analysis.QuaternionFourHCTube

/-! # Two-column quaternionic Gram determinant and shear reduction -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Hermitian
open QFour (size_add)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Datum X}
  (H : Hermitian A)

def area (x y : X) := A.dot x x * A.dot y y - size (H.h x y)

theorem area_le (x y : X) : H.area x y ≤ A.dot x x * A.dot y y :=
  sub_le_self _ (size_nonneg _)

theorem area_swap (x y : X) : H.area x y = H.area y x := by
  rw [area,area,H.flip x y,size_adj,mul_comm]

theorem area_orth {x y : X} (h : H.h x y = 0) : H.area x y = A.dot x x * A.dot y y := by
  simp [area,h,size]

theorem area_shear (x y : X) (q : Quat) : H.area x (y + A.R q x) = H.area x y := by
  have he : A.dot (A.R q x) (A.R q x) = A.dot x x * size q := by
    rw [← H.re,H.left,H.right,H.self,QMat.center_mul,mul_smul_right,QMat.adj_self_mul]
    simp only [Prod.smul_fst,Complex.real_smul,center,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  have hr : A.dot y (A.R q x) = (mul (adj (H.h x y)) q).1.re := by
    rw [← H.re,H.right,← H.flip]
  have hu : A.dot (y + A.R q x) (y + A.R q x) =
      A.dot y y + 2 * A.dot y (A.R q x) + A.dot x x * size q := by
    rw [map_add A.dot,LinearMap.add_apply,map_add,map_add,A.symm (A.R q x) y,he]
    ring
  rw [area,area,hu,hr,H.add,H.right,H.self,QMat.center_mul,size_add,size_smul,mul_smul_right]
  simp only [Prod.smul_fst,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- The perpendicular part of y after removing its projection on x. -/
theorem perpendicular {x : X} (hx : x ≠ 0) (y : X) :
    ∃ q, H.h x (y + A.R q x) = 0 := by
  obtain ⟨p,hp,_⟩ := inverse (H.h x x) (fun h ↦ hx (H.positive h))
  refine ⟨mul p (-H.h x y),?_⟩
  rw [H.add,H.right,mul_assoc',hp,QMat.e_mul,add_neg_cancel]

theorem area_pos {x y : X} (h : 0 < H.area x y) (g : A.G) :
    0 < H.area (g x) (g y) := by
  have hp : x ≠ 0 := by
    rintro rfl
    simp [area,H.zero_left,size] at h
  have hg : g x ≠ 0 := fun he ↦ hp (A.injective g (he.trans (A.zero_apply g).symm))
  obtain ⟨q,hq⟩ := H.perpendicular hg (g y)
  have hn : g y + A.R q (g x) ≠ 0 := by
    intro he
    have h₁ : y + A.R q x = 0 := A.injective g (by rw [A.add_apply,A.comm,A.zero_apply,he])
    rw [← H.area_shear x y q,h₁] at h
    simp [area,H.zero,size] at h
  rw [← H.area_shear (g x) (g y) q,H.area_orth hq]
  exact mul_pos (A.pos _ hg) (A.pos _ hn)

end BMSZ.Analysis.Principal.Model.Witt.Hermitian
