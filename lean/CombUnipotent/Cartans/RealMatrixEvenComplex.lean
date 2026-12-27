import CombUnipotent.Cartans.RealMatrixEvenConjugation
import CombUnipotent.Cartans.RealMatrixComplex

/-! # Complex type D normalizer and coset-preserving Weyl elements -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus
open CartanB (realIncl realIncl_injective)
open CartanB.Langlands (N Axis real_lines onTorus)
open CartanD.Langlands

variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]

namespace ComplexGroup
attribute [local instance] oddDecidable

def special (M : Mat t s r A) := M * gram _ * M.transpose = gram _ ∧ M.det = 1

def normalizes (M : Mat t s r A) : Prop :=
  (∀ z, Reciprocal z → ∃ w, Reciprocal w ∧ M * Matrix.diagonal z = Matrix.diagonal w * M) ∧
  (∀ w, Reciprocal w → ∃ z, Reciprocal z ∧ M * Matrix.diagonal z = Matrix.diagonal w * M)

theorem normalizes_iff (M : Mat t s r A) (a : ℂ) :
    ComplexWeyl.normalizes (augment M a) ↔ normalizes M := by
  simp [ComplexWeyl.normalizes,normalizes,← augment_diag,augment_mul,augment_eq]

def rep (g : SignedPerm (Axis t s r A)) (z : ComplexWeyl.Torus t s r A) : Mat t s r A :=
  matrix (onLines g) z.val

omit [Fintype A] in
theorem rep_inj {g h : SignedPerm (Axis t s r A)} {z w : ComplexWeyl.Torus t s r A}
    (he : rep g z = rep h w) : g = h ∧ z = w := by
  have hm := matrix_unique z.property he
  exact ⟨onLines_injective hm.1,Subtype.ext hm.2⟩

theorem rep_special (g : SignedPerm (Axis t s r A)) (z : ComplexWeyl.Torus t s r A) :
    special (rep g z) ↔ parity g = 1 := by
  rw [special,rep,determinant _ z.property]
  exact and_iff_right ((gram_iff _ _).mpr ⟨onLines_paired _,z.property⟩)

theorem rep_normalizes (g : SignedPerm (Axis t s r A)) (z : ComplexWeyl.Torus t s r A) :
    normalizes (rep g z) := (normalizes_iff _ _).mp (ComplexWeyl.representative_normalizes g z)

theorem complex_normalizer (M : Mat t s r A) :
    special M ∧ normalizes M ↔
    ∃! y : even (Axis t s r A) × ComplexWeyl.Torus t s r A, M = rep y.1.val y.2 := by
  constructor
  · rintro ⟨⟨hb,hd⟩,hn⟩
    obtain ⟨p,z,rfl⟩ := ComplexWeyl.monomial (left_ne_zero_of_mul_eq_one (det_sq hb))
      ((normalizes_iff _ 1).mpr hn)
    obtain ⟨hp,hz⟩ := (gram_iff _ _).mp hb
    obtain ⟨w,rfl,_⟩ := (paired_iff p).mp hp
    let g : even (Axis t s r A) := ⟨w,(determinant _ hz).symm.trans hd⟩
    refine ⟨(g,⟨z,hz⟩),rfl,?_⟩
    intro y hy
    have hu := rep_inj (g := y.1.val) (h := w) (z := y.2) (w := ⟨z,hz⟩) hy.symm
    exact Prod.ext (Subtype.ext hu.1) hu.2
  · rintro ⟨⟨g,z⟩,rfl,_⟩
    exact ⟨(rep_special _ _).mpr g.property,rep_normalizes _ _⟩

omit [Fintype A] in
theorem transports_iff (g : SignedPerm (Axis t s r A)) (z : ComplexWeyl.Torus t s r A)
    (x y : SignedPerm (Axis t s r A)) :
    transports (rep g z) x y ↔ y = g * x := by
  have he (i j : LinesOf t s r A) : rep g z i j ≠ 0 ↔ onLines g i = j := by
    simp [rep,matrix_apply,left_ne_zero_of_mul_eq_one (z.property i)]
  simp only [transports,he]
  rw [← onLines_injective.eq_iff,map_mul]
  exact ⟨fun h ↦ (Equiv.ext h).symm,fun h i ↦ (DFunLike.congr_fun h i).symm⟩

theorem integral_normalizer [Fintype B] [Fintype G] (M : Mat t s r A)
    (e : B ⊕ G ≃ Axis t s r A) :
    special M ∧ normalizes M ∧ (∃ g, transports M 1 g ∧ preserves e g) ↔
    ∃! y : Wreath.joint B G × ComplexWeyl.Torus t s r A, M = rep (block e y.1.val) y.2 := by
  constructor
  · rintro ⟨hs,hn,g,hg,hi⟩
    obtain ⟨⟨w,z⟩,rfl,_⟩ := (complex_normalizer M).mp ⟨hs,hn⟩
    rw [transports_iff,mul_one] at hg
    subst g
    obtain ⟨u,hu,_⟩ := (full_cross e w.val).mp ⟨hi,w.property⟩
    refine ⟨(u,z),congrArg (fun d ↦ rep d z) hu.symm,?_⟩
    rintro ⟨v,k⟩ hv
    have he := rep_inj (g := block e v.val) (h := w.val) (z := k) (w := z) hv.symm
    exact Prod.ext (Subtype.ext (block_inj e (he.1.trans hu.symm))) he.2
  · rintro ⟨⟨u,z⟩,rfl,_⟩
    have hu := (full_cross e (block e u.val)).mpr
      ⟨u,rfl,fun v h ↦ Subtype.ext (block_inj e h)⟩
    exact ⟨(rep_special _ _).mpr hu.2,rep_normalizes _ _,block e u.val,
      (transports_iff _ _ _ _).mpr (mul_one _).symm,hu.1⟩

end ComplexGroup

end BMSZ.Counting.RealMatrix.TypeDModel
