import CombUnipotent.Cartans.RealMatrixSeparation
import CombUnipotent.Cartans.RealParameterBAction

/-! # The odd orthogonal real matrix normalizer without a determinant restriction on signed axes -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus
open CartanB (realIncl realIncl_injective)
open CartanB.Langlands (N real_lines onTorus)

variable {t s r : ℕ} {A : Type} [DecidableEq A] [Fintype A]

attribute [local instance] oddDecidable

def representative (g : N t s r A) (z : Diagonal t s r A) : Odd (LinesOf t s r A) :=
  augment (matrix (onLines (realIncl g)) z.val) (parity (realIncl g))

theorem representative_inj {g h : N t s r A} {z w : Diagonal t s r A}
    (he : representative g z = representative h w) : g = h ∧ z = w := by
  have hm := matrix_unique z.property.1 (augment_eq.mp he).1
  exact ⟨realIncl_injective (onLines_injective hm.1),Subtype.ext hm.2⟩

theorem representative_special (ε : ℂ) (g : N t s r A) (z : Diagonal t s r A) :
    special ε (representative g z) := by
  rw [representative,special_iff,determinant _ z.property.1]
  have hp := parity_sq (realIncl g)
  refine ⟨⟨(gram_iff _ _).mpr ⟨onLines_paired _,z.property.1⟩,?_⟩,hp,
    (torus_compatible_iff (onLines_paired _) z.property.1).mpr ⟨real_lines g,z.property⟩,?_⟩
  · rw [mul_right_comm,hp,one_mul]
  · rcases mul_self_eq_one_iff.mp hp with h|h <;> simp [h]

theorem representative_normalizes (g : N t s r A) (z : Diagonal t s r A) :
    normalizes (representative g z) := by
  rw [representative,normalizes_iff]
  let p := onLines (realIncl g)
  have hp : PairedLines p := onLines_paired _
  have hc : Commute p (bar t s r A) := (real_lines g).1
  have hi : PairedLines p.symm := by
    intro x
    apply p.injective
    rw [p.apply_symm_apply,hp (p.symm x),p.apply_symm_apply]
  exact ⟨fun _ hu ↦ ⟨_,pullback hp hc hu,(intertwine_iff z.property.1).mpr rfl⟩,
    fun _ hv ↦ ⟨_,pullback hi (show Commute p.symm _ from hc.inv_left) hv,
      (intertwine_iff z.property.1).mpr (by ext x; simp [p])⟩⟩

theorem torus_action (g : N t s r A) (z y : Diagonal t s r A) :
    representative g z * Matrix.diagonal (extend y.val) =
      Matrix.diagonal (extend (onTorus g y).val) * representative g z := by
  rw [representative,← augment_diag,← augment_diag,augment_mul,augment_mul,mul_one,one_mul]
  exact (augment_eq.mpr ⟨(intertwine_iff z.property.1).mpr rfl,rfl⟩)

/-- All of the real signed normalizer occurs. The determinant on the
paired axes is compensated by the action on the single real axis. -/
theorem odd_normalizer (ε : ℂ) (M : Odd (LinesOf t s r A)) :
    special ε M ∧ normalizes M ↔
    ∃! y : N t s r A × Diagonal t s r A, M = representative y.1 y.2 := by
  constructor
  · rintro ⟨hs,hn⟩
    obtain ⟨P,a,rfl⟩ := preserve_axis hn
    rw [normalizes_iff] at hn
    rw [special_iff] at hs
    obtain ⟨p,z,rfl⟩ := monomial (left_ne_zero_of_mul_eq_one hs.2.1) hn
    obtain ⟨hp,hz⟩ := (gram_iff _ _).mp hs.1.1
    obtain ⟨hr,ht⟩ := (torus_compatible_iff hp hz).mp hs.2.2.1
    obtain ⟨w,rfl,_⟩ := (normalizer_iff p).mp ⟨hp,hr⟩
    let g : N t s r A := (((w.1,w.2.2),w.2.1.1),w.2.1.2)
    have he : a = parity (realIncl g) := by
      have hm := hs.2.1
      rw [determinant _ hz] at hm
      exact mul_left_cancel₀ (IsUnit.ne_zero ((Group.isUnit (realIncl g)).map parity))
        (hm.trans (parity_sq (realIncl g)).symm)
    subst a
    refine ⟨(g,⟨z,ht⟩),rfl,?_⟩
    intro y hy
    have hu := representative_inj (g := y.1) (h := g) (z := y.2) (w := ⟨z,ht⟩) hy.symm
    exact Prod.ext hu.1 hu.2
  · rintro ⟨⟨g,z⟩,rfl,_⟩
    exact ⟨representative_special ε g z,representative_normalizes g z⟩

end BMSZ.Counting.RealMatrix
