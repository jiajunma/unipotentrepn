import CombUnipotent.Specht.CartanStabilizerD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hyperbolic coordinates of a type D Cartan

A system of paired weight lines is indexed by I × Bool. A normalizing
monomial matrix must preserve the pairing, and its determinant must be one.
We derive the corresponding signed permutation group from both conditions.
-/

noncomputable section
namespace BMSZ.Counting.Wreath.TypeD.Lines
open Equiv Finset SignedPerm Paired Roots
open scoped Classical

variable {I : Type}

private def turn (z : ℂ) : Perm Bool :=
  if z = 1 then 1 else Equiv.swap false true

private theorem turn_apply (z : ℂ) (b : Bool) : turn z b = if z = 1 then b else !b := by
  by_cases hz : z = 1 <;> cases b <;> simp [turn,hz]

/-- Permute the pairs and exchange the two lines at precisely the negative coordinates. -/
def onLines : SignedPerm I →* Perm (Doubled I) where
  toFun g := prodCongrLeft (fun _ : Bool ↦ g.π) * prodCongrRight (fun i ↦ turn (g.ε i))
  map_one' := by
    apply Equiv.ext
    rintro ⟨i,b⟩
    change ((1 : SignedPerm I).π i,turn ((1 : SignedPerm I).ε i) b) = (i,b)
    simp [turn_apply]
  map_mul' g h := by
    apply Equiv.ext
    rintro ⟨i,b⟩
    change ((g*h).π i, turn ((g*h).ε i) b) = (g.π (h.π i),turn (g.ε (h.π i)) (turn (h.ε i) b))
    rcases g.signs (h.π i) with hg|hg <;> rcases h.signs i with hh|hh <;>
      norm_num [turn_apply,hg,hh]

theorem onLines_apply (g : SignedPerm I) (i : I) (b : Bool) :
    onLines g (i,b) = (g.π i,if g.ε i = 1 then b else !b) :=
  Prod.ext rfl (turn_apply _ _)

theorem onLines_injective : Function.Injective (onLines (I := I)) := by
  intro g h he
  have hs (i : I) := DFunLike.congr_fun he (i,false)
  refine SignedPerm.ext (Equiv.ext fun i ↦ congrArg Prod.fst (hs i)) ?_
  funext i
  have ha := hs i
  rcases g.signs i with hg|hg <;> rcases h.signs i with hh|hh <;>
    first | exact hg.trans hh.symm | norm_num [onLines_apply,hg,hh] at ha

/-- Interchanging partners is the involution defined by the bilinear form. -/
def PairedLines (p : Perm (Doubled I)) : Prop := Function.Commute p (Paired.swap I)

theorem onLines_paired (g : SignedPerm I) : PairedLines (onLines g) := by
  rintro ⟨i,b⟩
  simp only [Paired.swap_apply,onLines_apply]
  split <;> rfl

private theorem base_eq {p : Perm (Doubled I)} (h : PairedLines p) (x : Doubled I) :
    (p x).1 = (p (x.1,false)).1 := by
  rcases x with ⟨i,_|_⟩
  · rfl
  have he := congrArg Prod.fst (h (i,false))
  exact he

/-- A permutation commuting with partner exchange permutes the underlying pairs. -/
theorem base {p : Perm (Doubled I)} (h : PairedLines p) :
    ∃ q : Perm I, ∀ x, (p x).1 = q x.1 := by
  have hi : PairedLines p.symm := by
    intro x
    apply p.injective
    rw [p.apply_symm_apply,h (p.symm x),p.apply_symm_apply]
  let q : Perm I :=
    { toFun := fun i ↦ (p (i,false)).1
      invFun := fun i ↦ (p.symm (i,false)).1
      left_inv := fun i ↦ (base_eq hi (p (i,false))).symm.trans (by simp)
      right_inv := fun i ↦ (base_eq h (p.symm (i,false))).symm.trans (by simp) }
  exact ⟨q,base_eq h⟩

theorem paired_iff (p : Perm (Doubled I)) :
    PairedLines p ↔ ∃! g : SignedPerm I, onLines g = p := by
  constructor
  · intro hp
    obtain ⟨q,hq⟩ := base hp
    let g : SignedPerm I := ⟨q,fun i ↦ if (p (i,false)).2 then -1 else 1,
      fun _ ↦ by split <;> simp⟩
    have h (i : I) : onLines g (i,false) = p (i,false) := by
      refine Prod.ext (hq (i,false)).symm ?_
      rw [onLines_apply]
      cases he : (p (i,false)).2 <;> norm_num [g,he]
    have he : onLines g = p := by
      apply Equiv.ext
      rintro ⟨i,_|_⟩
      · exact h i
      exact ((onLines_paired g (i,false)).trans (congrArg (Paired.swap I) (h i))).trans
        (hp (i,false)).symm
    exact ⟨g,he,fun y hy ↦ onLines_injective (hy.trans he.symm)⟩
  · rintro ⟨g,rfl,_⟩
    exact onLines_paired g

variable [DecidableEq I] [Fintype I]

/-- A pair permutation contributes twice to the sign, an internal exchange once. -/
theorem sign_onLines (g : SignedPerm I) :
    (((Perm.sign (onLines g)) : ℤ) : ℂ) = parity g := by
  change (((Perm.sign (prodCongrLeft (fun _ : Bool ↦ g.π) *
    prodCongrRight (fun i ↦ turn (g.ε i)))) : ℤ) : ℂ) = _
  rw [map_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight,Fintype.prod_bool,
    Int.units_mul_self,one_mul,Units.coe_prod,Int.cast_prod,parity_apply]
  apply prod_congr rfl
  intro i _
  rcases g.signs i with h|h <;> norm_num [turn,h,Perm.sign_swap]

/-- Row x of the monomial matrix sends its basis vector to z(x) times the p(x) line. -/
def matrix (p : Perm (Doubled I)) (z : Doubled I → ℂ) : Matrix (Doubled I) (Doubled I) ℂ :=
  (Matrix.diagonal z).submatrix id (p⁻¹ : Perm _)

/-- Off-diagonal Gram matrix in the paired basis. -/
def gram (I : Type) [DecidableEq I] : Matrix (Doubled I) (Doubled I) ℂ :=
  Matrix.of fun x y ↦ if Paired.swap I x = y then 1 else 0

def Reciprocal (z : Doubled I → ℂ) : Prop := ∀ x, z x * z (Paired.swap I x) = 1

omit [Fintype I] in
theorem matrix_apply (p : Perm (Doubled I)) (z : Doubled I → ℂ) (x y : Doubled I) :
    matrix p z x y = if p x = y then z x else 0 := by
  simp [matrix,Matrix.diagonal_apply,Perm.inv_def,Equiv.eq_symm_apply]

theorem gram_entry (p : Perm (Doubled I)) (z : Doubled I → ℂ) (x y : Doubled I) :
    (matrix p z * gram I * (matrix p z).transpose) x y =
      if Paired.swap I (p x) = p y then z x * z y else 0 := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,matrix_apply,ite_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,mul_ite,mul_zero]
  simp [gram,ite_mul]

theorem gram_iff (p : Perm (Doubled I)) (z : Doubled I → ℂ) :
    matrix p z * gram I * (matrix p z).transpose = gram I ↔ PairedLines p ∧ Reciprocal z := by
  constructor
  · intro h
    have ha (x : Doubled I) := congrArg (fun A : Matrix _ _ ℂ ↦ A x (Paired.swap I x)) h
    have he (x : Doubled I) : p (Paired.swap I x) = Paired.swap I (p x) ∧
        z x * z (Paired.swap I x) = 1 := by
      have hk := ha x
      rw [gram_entry] at hk
      simp only [gram,Matrix.of_apply,ite_true] at hk
      split at hk
      · exact ⟨(by assumption : Paired.swap I (p x) = p (Paired.swap I x)).symm,hk⟩
      · exact (zero_ne_one hk).elim
    exact ⟨fun x ↦ (he x).1,fun x ↦ (he x).2⟩
  · rintro ⟨hp,hz⟩
    ext x y
    rw [gram_entry,← hp x]
    simp only [p.injective.eq_iff]
    by_cases he : Paired.swap I x = y
    · subst y
      simp [gram,hz x]
    · simp [gram,he]

omit [DecidableEq I] in
theorem reciprocal_prod {z : Doubled I → ℂ} (hz : Reciprocal z) : ∏ x, z x = 1 := by
  rw [Fintype.prod_prod_type]
  apply prod_eq_one
  intro i _
  rw [Fintype.prod_bool]
  exact hz (i,true)

theorem determinant (g : SignedPerm I) {z : Doubled I → ℂ} (hz : Reciprocal z) :
    (matrix (onLines g) z).det = parity g := by
  rw [matrix,Matrix.det_permute',Matrix.det_diagonal,reciprocal_prod hz,mul_one,
    Perm.sign_inv,sign_onLines]

/-- Exactly one parity condition survives for a determinant-one paired isometry. -/
theorem special_iff (p : Perm (Doubled I)) (z : Doubled I → ℂ) :
    (matrix p z * gram I * (matrix p z).transpose = gram I ∧ (matrix p z).det = 1) ↔
      Reciprocal z ∧ ∃! g : even I, onLines g.val = p := by
  rw [gram_iff]
  constructor
  · rintro ⟨⟨hp,hz⟩,hd⟩
    obtain ⟨g,rfl,_⟩ := (paired_iff p).mp hp
    rw [determinant g hz] at hd
    exact ⟨hz,⟨g,hd⟩,rfl,fun y hy ↦ Subtype.ext (onLines_injective hy)⟩
  · rintro ⟨hz,g,rfl,_⟩
    exact ⟨⟨onLines_paired _,hz⟩,(determinant g.val hz).trans g.prop⟩

/-- A split permutation is allowed precisely when there is a single overall
determinant condition and the two component-character colours are preserved. -/
theorem split_stabilizer (c d : ℕ) (g : SignedPerm (Fin c ⊕ Fin d))
    {z : Doubled (Fin c ⊕ Fin d) → ℂ} (hz : Reciprocal z) :
    ((matrix (onLines g) z).det = 1 ∧
      ∀ x, (onLines g x).1.isRight = x.1.isRight) ↔
    ∃! u : stabilizer 0 0 0 c d, merge 0 0 0 c d u.val = (1,1,g) := by
  have ha : (∀ x, (onLines g x).1.isRight = x.1.isRight) ↔
      cross g (splitChar c d) = splitChar c d := by
    rw [splitChar,cross_signChar,signChar_bijective.1.eq_iff]
    rw [funext_iff]
    exact Iff.trans ⟨fun h i ↦ h (i,false),fun h x ↦ h x.1⟩ (fixes_symm ..).symm
  let a : Normalizer 0 0 0 (Fin c ⊕ Fin d) := (1,1,g)
  have he : (matrix (onLines g) z).det = 1 ↔ a ∈ realWeyl 0 0 0 _ := by
    rw [determinant g hz,real_parity]
    simp [a]
  rw [he,ha]
  change a ∈ realWeyl 0 0 0 _ ∧ cross a.2.2 _ = _ ↔ _
  rw [← stabilizer_iff]
  exact ⟨fun ⟨u,hu⟩ ↦ ⟨u,hu,fun v hv ↦ Subtype.ext
    (merge_injective 0 0 0 c d (hv.trans hu.symm))⟩,ExistsUnique.exists⟩

end BMSZ.Counting.Wreath.TypeD.Lines
