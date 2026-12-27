import CombUnipotent.Moment.Parity
import CombUnipotent.Classical.Models

/-! # Isometric embeddings of graded spaces by the two dimension inequalities -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Space

variable {ε d : ℂ} {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

open ClassicalSpace

variable (A : Space ε d V) (B : Space ε d W)

def Embeds := ∃ i : V →ₗ[ℂ] W, Function.Injective i ∧
  (∀ x y, B.B (i x) (i y) = A.B x y) ∧ (∀ x, B.S (i x) = i (A.S x))

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
theorem Embeds.le {A : Space ε d V} {B : Space ε d W} (h : A.Embeds B) (a : ℂ) :
    A.dim a ≤ B.dim a := by
  obtain ⟨i,hi,_,hg⟩ := h
  let j := i.comp (eigenspace A.S a).subtype
  have he (x : eigenspace A.S a) : j x ∈ eigenspace B.S a := by
    rw [mem_eigenspace_iff]
    change B.S (i x.val) = a • i x.val
    rw [hg,mem_eigenspace_iff.mp x.prop,map_smul]
  exact finrank_le_finrank_of_injective
    (f := j.codRestrict _ he) (fun x y hxy ↦ Subtype.ext (hi (congrArg Subtype.val hxy)))

theorem embeds_of_sum [FiniteDimensional ℂ U] (R : Space ε d U)
    (hp : A.dim 1 + R.dim 1 = B.dim 1)
    (hn : A.dim (-1) + R.dim (-1) = B.dim (-1)) :
    A.Embeds B := by
  obtain ⟨f,h⟩ := ((A.sum R).classification B).mpr
    ⟨(A.dim_sum R _).trans hp,(A.dim_sum R _).trans hn⟩
  refine ⟨f.toLinearMap.comp (LinearMap.inl ℂ V U),
    fun _ _ e ↦ congrArg Prod.fst (f.injective e),?_,?_⟩
  · intro x y
    change B.B (f (x,0)) (f (y,0)) = _
    rw [h.form]
    simp [sum,sumForm_apply]
  · intro x
    change B.S (f (x,0)) = f (A.S x,0)
    rw [h.grade]
    simp [sum]

theorem embeds_of_model [FiniteDimensional ℂ U] (R : ClassicalSpace U)
    (hε : R.ε = ε) (hd : R.d = d)
    (hp : A.dim 1 + R.gradingSignature.1 = B.dim 1)
    (hn : A.dim (-1) + R.gradingSignature.2 = B.dim (-1)) :
    A.Embeds B := by
  subst ε d
  exact A.embeds_of_sum B (graded R) hp hn

/-- With multiplier one the two alternating deficits are even. With multiplier
minus one the two deficits coincide. All four residual models therefore exist. -/
theorem embeds_iff (hε : ε * ε = 1) (hd : d * d = 1) :
    A.Embeds B ↔ A.dim 1 ≤ B.dim 1 ∧ A.dim (-1) ≤ B.dim (-1) := by
  refine ⟨fun h ↦ ⟨h.le _,h.le _⟩,?_⟩
  rintro ⟨hp,hn⟩
  let p := B.dim 1 - A.dim 1
  let n := B.dim (-1) - A.dim (-1)
  rcases mul_self_eq_one_iff.mp hd with hd | hd
  · rcases mul_self_eq_one_iff.mp hε with he | he
    · apply A.embeds_of_model B (ClassicalSpace.orthogonal p n) he.symm hd.symm <;>
        rw [orthogonal_signature] <;> dsimp [p,n] <;> omega
    · have even (a : ℂ) (ha : a*a = 1) :
          A.dim a % 2 = 0 ∧ B.dim a % 2 = 0 := ⟨A.even hd he ha,B.even hd he ha⟩
      obtain ⟨ep,fp⟩ := even 1 (one_mul _)
      obtain ⟨en,fn⟩ := even (-1) (by simp)
      apply A.embeds_of_model B (quaternionicSymplectic (p/2) (n/2)) he.symm hd.symm <;>
        rw [quaternionicSymplectic_signature] <;> dsimp [p,n] <;> omega
  · have ha := A.balance hd
    have hb := B.balance hd
    rcases mul_self_eq_one_iff.mp hε with he | he
    · apply A.embeds_of_model B (quaternionicOrthogonal p) he.symm hd.symm <;>
        rw [quaternionicOrthogonal_signature] <;> dsimp [p] <;> omega
    · apply A.embeds_of_model B (symplectic p) he.symm hd.symm <;>
        rw [symplectic_signature] <;> dsimp [p] <;> omega

end Space

end BMSZ.Moment
