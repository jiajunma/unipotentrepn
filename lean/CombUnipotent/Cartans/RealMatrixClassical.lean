import CombUnipotent.Classical.RealForm
import CombUnipotent.Classical.Models
import CombUnipotent.Cartans.RealMatrixOdd

/-! # Classical spaces in a paired orthogonal basis -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

/-- The partner permutation, real structure and their signs in a
hyperbolic basis, with fixed points permitted for odd dimension. -/
structure FormData (I : Type) where
  partner : Perm I
  real : Perm I
  partner_sq : ∀ i, partner (partner i) = i
  real_sq : ∀ i, real (real i) = i
  commute : ∀ i, real (partner i) = partner (real i)
  b : I → ℂ
  j : I → ℂ
  b_sq : ∀ i, b i * b i = 1
  j_sq : ∀ i, j i * j i = 1
  b_partner : ∀ i, b (partner i) = b i
  j_partner : ∀ i, j (partner i) = j i
  b_real : ∀ i, b (real i) = b i
  j_real : ∀ i, j (real i) = j i

namespace FormData
variable {I : Type} (D : FormData I)

abbrev Vec (I : Type) := I → ℂ

def grade : Perm I := D.partner * D.real
def sign (i : I) := D.b i * D.j i

theorem grade_apply (i : I) : D.grade i = D.partner (D.real i) := rfl
theorem grade_sq (i : I) : D.grade (D.grade i) = i := by
  rw [grade_apply,grade_apply,D.commute,D.real_sq,D.partner_sq]

theorem sign_sq (i : I) : D.sign i * D.sign i = 1 := by
  rw [sign,mul_mul_mul_comm,D.b_sq,D.j_sq,one_mul]

theorem b_conj (i : I) : conj (D.b i) = D.b i := by
  rcases mul_self_eq_one_iff.mp (D.b_sq i) with h|h <;> simp [h]

theorem j_conj (i : I) : conj (D.j i) = D.j i := by
  rcases mul_self_eq_one_iff.mp (D.j_sq i) with h|h <;> simp [h]

theorem sign_partner (i : I) : D.sign (D.partner i) = D.sign i := by
  simp only [sign,D.b_partner,D.j_partner]

theorem sign_real (i : I) : D.sign (D.real i) = D.sign i := by
  simp only [sign,D.b_real,D.j_real]

def J : Vec I →ₗ⋆[ℂ] Vec I where
  toFun x i := D.j i * conj (x (D.real i))
  map_add' x y := by ext i : 1; simp [mul_add]
  map_smul' a x := by ext i : 1; simp [mul_left_comm]

def L : Module.End ℂ (Vec I) where
  toFun x i := D.sign i * x (D.grade i)
  map_add' x y := by ext i : 1; simp [mul_add]
  map_smul' a x := by ext i : 1; simp [mul_left_comm]

theorem J_apply (x : Vec I) (i : I) :
    D.J x i = D.j i * conj (x (D.real i)) := rfl
theorem L_apply (x : Vec I) (i : I) :
    D.L x i = D.sign i * x (D.grade i) := rfl

theorem J_sq (x : Vec I) : D.J (D.J x) = x := by
  funext i
  rw [J_apply,J_apply,map_mul,D.j_real,D.j_conj,D.real_sq,starRingEnd_apply,
    starRingEnd_apply,star_star,← mul_assoc,D.j_sq,one_mul]

theorem L_sq (x : Vec I) : D.L (D.L x) = x := by
  funext i
  have h : D.sign (D.grade i) = D.sign i := by rw [grade_apply,sign_partner,sign_real]
  rw [L_apply,L_apply,h,D.grade_sq,← mul_assoc,D.sign_sq,one_mul]

theorem JL (x : Vec I) : D.J (D.L x) = D.L (D.J x) := by
  funext i
  rw [J_apply,L_apply,L_apply,J_apply,sign_real,grade_apply,grade_apply,
    D.commute,D.real_sq,D.j_partner,D.j_real,map_mul,sign]
  simp only [map_mul,D.j_conj,D.b_conj]
  ring

variable [Fintype I]

def B : LinearMap.BilinForm ℂ (Vec I) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ∑ i, D.b i * x i * y (D.partner i))
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intros; ring)

theorem B_apply (x y : Vec I) :
    D.B x y = ∑ i, D.b i * x i * y (D.partner i) := rfl

theorem symmetric (x y : Vec I) : D.B y x = D.B x y := by
  rw [B_apply,B_apply,← Equiv.sum_comp D.partner]
  apply sum_congr rfl
  intro i _
  rw [D.partner_sq,D.b_partner]
  ring

theorem B_J (x y : Vec I) : D.B (D.J x) (D.J y) = conj (D.B x y) := by
  rw [B_apply,B_apply,map_sum,← Equiv.sum_comp D.real (fun i ↦ conj (D.b i * x i * y (D.partner i)))]
  apply sum_congr rfl
  intro i _
  simp only [J_apply,D.j_partner,D.commute,D.b_real,map_mul,D.b_conj]
  linear_combination D.b i * conj (x (D.real i)) * conj (y (D.partner (D.real i))) * D.j_sq i

theorem B_L (x y : Vec I) : D.B (D.L x) (D.L y) = D.B x y := by
  rw [B_apply,B_apply,← Equiv.sum_comp D.grade (fun i ↦ D.b i * x i * y (D.partner i))]
  apply sum_congr rfl
  intro i _
  simp only [L_apply,D.sign_partner,grade_apply,D.commute,D.partner_sq,D.b_partner,D.b_real]
  linear_combination D.b i * x (D.partner (D.real i)) * y (D.real i) * D.sign_sq i

theorem hermitian (x y : Vec I) : D.B (D.L x) (D.J y) = ∑ i, x i * conj (y i) := by
  rw [B_apply,← Equiv.sum_comp D.grade (fun i ↦ x i * conj (y i))]
  apply sum_congr rfl
  intro i _
  rw [L_apply,J_apply,D.commute,D.j_partner,← grade_apply]
  have he := D.sign_sq i
  rw [sign] at he ⊢
  linear_combination x (D.grade i) * conj (y (D.grade i)) * he

def space : ClassicalSpace (Vec I) where
  ε := 1
  d := 1
  ε_sq := one_mul _
  d_sq := one_mul _
  B := D.B
  J := D.J
  L := D.L
  B_swap x y := (D.symmetric x y).trans (one_mul _).symm
  J_sq x := by rw [D.J_sq,one_mul,one_smul]
  L_sq x := by rw [D.L_sq,one_smul]
  B_J := D.B_J
  B_L := D.B_L
  comm := D.JL
  pos x hx := by
    rw [D.hermitian,Complex.re_sum]
    simp only [Complex.mul_conj,Complex.ofReal_re]
    refine sum_pos' (fun i _ ↦ Complex.normSq_nonneg _) ?_
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩

theorem space_S : D.space.S = D.L := by
  simp [ClassicalSpace.S,ClassicalSpace.phase,space]

end FormData

end BMSZ.Counting.RealMatrix
