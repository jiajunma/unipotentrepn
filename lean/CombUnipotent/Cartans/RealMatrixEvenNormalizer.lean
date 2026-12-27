import CombUnipotent.Cartans.RealParameterDLift
import CombUnipotent.Cartans.RealMatrixNormalizer

/-! # The full orthogonal normalizer and the determinant on real weight lines -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus
open CartanB (realIncl realIncl_injective)
open CartanB.Langlands (N Axis real_lines onTorus)
open CartanD.Langlands

variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]

abbrev Mat (t s r : ℕ) (A : Type) := Matrix (LinesOf t s r A) (LinesOf t s r A) ℂ

theorem gram_sq (I : Type) [DecidableEq I] [Fintype I] : gram I * gram I = 1 := by
  ext i j
  simp only [Matrix.mul_apply,gram,Matrix.of_apply,ite_mul,zero_mul,one_mul,
    sum_ite_eq,mem_univ,ite_true]
  rcases i with ⟨i,b⟩
  simp [Paired.swap_apply,Matrix.one_apply]

theorem det_sq {M : Mat t s r A} (h : M * gram _ * M.transpose = gram _) :
    M.det * M.det = 1 := by
  have hd := congrArg Matrix.det (gram_sq (Axis t s r A))
  rw [Matrix.det_mul,Matrix.det_one] at hd
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_right_comm] at he
  exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hd) (he.trans (one_mul _).symm)

def orthogonal (M : Mat t s r A) := M * gram _ * M.transpose = gram _ ∧ Compatible M

def representative (g : N t s r A) (z : Diagonal t s r A) : Mat t s r A :=
  matrix (onLines (realIncl g)) z.val

omit [Fintype A] in
theorem representative_inj {g h : N t s r A} {z w : Diagonal t s r A}
    (he : representative g z = representative h w) : g = h ∧ z = w := by
  have hm := matrix_unique z.property.1 he
  exact ⟨realIncl_injective (onLines_injective hm.1),Subtype.ext hm.2⟩

theorem representative_orthogonal (g : N t s r A) (z : Diagonal t s r A) :
    orthogonal (representative g z) :=
  ⟨(gram_iff _ _).mpr ⟨onLines_paired _,z.property.1⟩,
    (torus_compatible_iff (onLines_paired _) z.property.1).mpr ⟨real_lines g,z.property⟩⟩

theorem representative_normalizes (g : N t s r A) (z : Diagonal t s r A) :
    Normalizes (representative g z) :=
  (RealMatrix.normalizes_iff _ _).mp (RealMatrix.representative_normalizes g z)

theorem representative_det (g : N t s r A) (z : Diagonal t s r A) :
    (representative g z).det = parity (CartanD.incl g) := by
  rw [CartanD.det_incl]
  exact determinant _ z.property.1

theorem normalizer (M : Mat t s r A) :
    orthogonal M ∧ Normalizes M ↔
    ∃! y : N t s r A × Diagonal t s r A, M = representative y.1 y.2 := by
  constructor
  · rintro ⟨⟨hb,hj⟩,hn⟩
    obtain ⟨p,z,rfl⟩ := monomial (left_ne_zero_of_mul_eq_one (det_sq hb)) hn
    obtain ⟨hp,hz⟩ := (gram_iff _ _).mp hb
    obtain ⟨hr,ht⟩ := (torus_compatible_iff hp hz).mp hj
    obtain ⟨w,rfl,_⟩ := (normalizer_iff p).mp ⟨hp,hr⟩
    let g : N t s r A := CartanD.toMatrix.symm w
    refine ⟨(g,⟨z,ht⟩),rfl,?_⟩
    intro y hy
    have hu := representative_inj (g := y.1) (h := g) (z := y.2) (w := ⟨z,ht⟩) hy.symm
    exact Prod.ext hu.1 hu.2
  · rintro ⟨⟨g,z⟩,rfl,_⟩
    exact ⟨representative_orthogonal g z,representative_normalizes g z⟩

end BMSZ.Counting.RealMatrix.TypeDModel
