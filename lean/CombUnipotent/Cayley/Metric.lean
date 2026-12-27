import CombUnipotent.Cayley.Ratio

/-! # A positive Cartan operator adapted to the divided power basis -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Block
open StringSpace

variable {n : ℕ}

variable (D : ClassicalSpace V)

def L (n : ℕ) : Module.End ℂ (Fin (n+1) → V) where
  toFun x i := coef i • D.L (x i.rev)
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' c _ := by ext; simp [smul_comm c]

theorem apply_L (x : Fin (n+1) → V) (i) :
    L D n x i = coef i • D.L (x i.rev) := rfl

theorem paired (x y : Fin (n+1) → V) :
    pairing D n (L D n x) (L D n y) = pairing D n x y := by
  rw [pairing_apply,pairing_apply,← sum_rev (fun i ↦ weight i * D.B (x i) (y i.rev))]
  apply Finset.sum_congr rfl
  intro i _
  rw [apply_L,apply_L,Fin.rev_rev,map_smul D.B,LinearMap.smul_apply,
    map_smul,D.B_L,smul_eq_mul,smul_eq_mul,← mul_assoc (coef i) (coef i.rev),coef_prod,← mul_assoc,
    mul_comm (weight i),← reverse]

theorem pos (x : Fin (n+1) → V) (hx : x ≠ 0) :
    0 < (pairing D n (L D n x) (real D n x)).re := by
  rw [pairing_apply,re_sum]
  simp only [apply_L,real_apply,coef,map_smul,LinearMap.smul_apply,smul_eq_mul,
    ← mul_assoc,StringSpace.sq,one_mul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  apply Finset.sum_pos'
  · intro i _
    by_cases h : x i.rev = 0
    · simp [h]
    exact (mul_pos (positive i) (D.pos _ h)).le
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    refine ⟨i.rev,Finset.mem_univ _,mul_pos (positive _) ?_⟩
    rw [Fin.rev_rev]
    exact D.pos _ hi

/-- Replaces only the Cartan operator, keeping the real space and the
primitive form of each string unchanged. -/
def metric (n : ℕ) : ClassicalSpace (Fin (n+1) → V) where
  __ := space D n
  L := L D n
  L_sq x := by
    ext i
    change L D n (L D n x) i = ((D.d * (-1)^n) • x) i
    rw [apply_L,apply_L,Fin.rev_rev,map_smul,D.L_sq,smul_smul,coef_prod,
      smul_smul,mul_comm,Pi.smul_apply]
  B_L := paired D
  comm x := by
    ext i
    change real D n (L D n x) i = L D n (real D n x) i
    simp [real_apply,apply_L,map_smulₛₗ,D.comm,coef_real]
  pos := pos D

end Block

end BMSZ.Cayley
