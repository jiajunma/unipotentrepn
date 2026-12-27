import CombUnipotent.Cartans.RealMatrixForms

/-! # Rank-two skew endomorphisms and their Cartan involution -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.FormData
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open LinearMap.BilinForm
variable {I : Type} [Fintype I] (D : FormData I)

/-- The skew transformation associated to an exterior product. -/
def wedge (x y : Vec I) : Module.End ℂ (Vec I) :=
  (D.B x).smulRight y - (D.B y).smulRight x

theorem wedge_apply (x y z : Vec I) :
    D.wedge x y z = D.B x z • y - D.B y z • x := rfl

theorem wedge_flip (x y : Vec I) : D.wedge x y = -D.wedge y x := by
  rw [wedge,wedge,neg_sub]

theorem wedge_smul (a b : ℂ) (x y : Vec I) :
    D.wedge (a • x) (b • y) = (a*b) • D.wedge x y := by
  apply LinearMap.ext
  intro z
  simp only [wedge_apply,smul_left,LinearMap.smul_apply,smul_sub,smul_smul]
  congr 2 <;> ring

theorem wedge_mem (x y : Vec I) : D.wedge x y ∈ D.space.g := by
  intro u v
  change D.B (D.wedge x y u) v + D.B u (D.wedge x y v) = 0
  rw [D.symmetric (D.wedge x y v) u,wedge_apply,wedge_apply,sub_left,sub_left,
    smul_left,smul_left,smul_left,smul_left]
  ring

theorem wedge_theta (x y : Vec I) :
    D.space.theta (D.wedge x y) = D.wedge (D.L x) (D.L y) := by
  apply LinearMap.ext
  intro z
  have h (u : Vec I) : D.B (D.L u) z = D.B u (D.L z) := by
    rw [← D.B_L u (D.L z),D.L_sq]
  rw [ClassicalSpace.theta_apply,D.space_S,wedge_apply,wedge_apply,map_sub,map_smul,
    map_smul,h,h]

variable [DecidableEq I]
def letter (i : I) : Vec I := Pi.single i 1

omit [Fintype I] in
theorem letter_apply (i k : I) : letter i k = if k = i then 1 else 0 := Pi.single_apply _ _ _

omit [Fintype I] in
theorem L_letter (i : I) : D.L (letter i) = D.sign i • letter (D.grade i) := by
  have he (k : I) : D.grade k = i ↔ k = D.grade i := by
    rw [← D.grade.injective.eq_iff (a := k) (b := D.grade i),D.grade_sq]
  funext k
  simp only [L_apply,letter_apply,Pi.smul_apply,smul_eq_mul,he]
  by_cases h : k = D.grade i
  · subst k
    simp [D.grade_apply,sign_partner,sign_real]
  · simp [h]

theorem B_letter (i : I) (x : Vec I) : D.B (letter i) x = D.b i * x (D.partner i) := by
  simp [B_apply,letter_apply,mul_ite,ite_mul]

def root (i j : I) := D.wedge (letter i) (letter j)

theorem root_ne {i j : I} (h : i ≠ j) : D.root i j ≠ 0 := by
  intro he
  have hx := congrArg (fun f : Module.End ℂ (Vec I) ↦ f (letter (D.partner i)) j) he
  simp [root,wedge_apply,B_letter,letter_apply,h.symm,
    left_ne_zero_of_mul_eq_one (D.b_sq i)] at hx

theorem root_theta (i j : I) :
    D.space.theta (D.root i j) = (D.sign i * D.sign j) • D.root (D.grade i) (D.grade j) := by
  rw [root,wedge_theta,L_letter,L_letter,wedge_smul]
  rfl

theorem compact_iff {i j : I} :
    D.root i j ∈ D.space.k ↔ D.space.theta (D.root i j) = D.root i j := by
  rw [ClassicalSpace.mem_k,root,and_iff_right (D.wedge_mem _ _)]

theorem noncompact_iff {i j : I} :
    D.root i j ∈ D.space.p ↔ D.space.theta (D.root i j) = -D.root i j := by
  rw [ClassicalSpace.mem_p,root,and_iff_right (D.wedge_mem _ _)]

end BMSZ.Counting.RealMatrix.FormData
