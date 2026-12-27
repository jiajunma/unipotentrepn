import CombUnipotent.Cartans.RealMatrixSeparationComplex
import CombUnipotent.Cartans.RealMatrixConjugation
import CombUnipotent.Cartans.RealParameterCoset

/-! # The complex normalizer and the exact integral Weyl group of the odd torus -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.ComplexWeyl
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines CartanB.Langlands
attribute [local instance] oddDecidable

variable {t s r : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]

abbrev Torus (t s r : ℕ) (A : Type) := {z : LinesOf t s r A → ℂ // Reciprocal z}

def special (ε : ℂ) (M : Odd (LinesOf t s r A)) : Prop :=
  M * augment (gram _) ε * M.transpose = augment (gram _) ε ∧ M.det = 1

theorem special_iff (ε : ℂ) (M : Matrix (LinesOf t s r A) (LinesOf t s r A) ℂ) (a : ℂ) :
    special ε (augment M a) ↔
      (M * gram _ * M.transpose = gram _ ∧ a * ε * a = ε) ∧ M.det * a = 1 := by
  rw [special,augment_transpose,augment_mul,augment_mul,augment_eq,augment_det]

def representative (w : SignedPerm (Axis t s r A)) (z : Torus t s r A) :
    Odd (LinesOf t s r A) := augment (matrix (onLines w) z.val) (parity w)

theorem representative_inj {g h : SignedPerm (Axis t s r A)} {z w : Torus t s r A}
    (he : representative g z = representative h w) : g = h ∧ z = w := by
  have hm := matrix_unique z.property (augment_eq.mp he).1
  exact ⟨onLines_injective hm.1,Subtype.ext hm.2⟩

theorem representative_special (ε : ℂ) (g : SignedPerm (Axis t s r A)) (z : Torus t s r A) :
    special ε (representative g z) := by
  rw [representative,special_iff,determinant _ z.property]
  have hp := parity_sq g
  refine ⟨⟨(gram_iff _ _).mpr ⟨onLines_paired _,z.property⟩,?_⟩,hp⟩
  rw [mul_right_comm,hp,one_mul]

theorem representative_normalizes (g : SignedPerm (Axis t s r A)) (z : Torus t s r A) :
    normalizes (representative g z) := by
  simp only [normalizes,representative,← augment_diag,augment_mul,one_mul,mul_one,augment_eq,
    eq_self,and_true,intertwine_iff z.property]
  have pull (q : SignedPerm (Axis t s r A)) (u : LinesOf t s r A → ℂ) (hu : Reciprocal u) :
      Reciprocal (u ∘ (onLines q)) := by
    intro i
    simp only [Function.comp_apply,onLines_paired q i,hu _]
  exact ⟨fun u hu ↦ ⟨_,pull g u hu,rfl⟩,
    fun v hv ↦ ⟨_,pull g⁻¹ v hv,by ext; simp⟩⟩

theorem complex_normalizer (ε : ℂ) (M : Odd (LinesOf t s r A)) :
    special ε M ∧ normalizes M ↔
    ∃! y : SignedPerm (Axis t s r A) × Torus t s r A, M = representative y.1 y.2 := by
  constructor
  · rintro ⟨hs,hn⟩
    obtain ⟨P,a,rfl⟩ := preserve_axis hn
    rw [special_iff] at hs
    obtain ⟨p,z,rfl⟩ := monomial (left_ne_zero_of_mul_eq_one hs.2) hn
    obtain ⟨hp,hz⟩ := (gram_iff _ _).mp hs.1.1
    obtain ⟨w,rfl,_⟩ := (paired_iff p).mp hp
    have he : a = parity w := by
      have hm := hs.2
      rw [determinant _ hz] at hm
      exact mul_left_cancel₀ (IsUnit.ne_zero ((Group.isUnit w).map parity))
        (hm.trans (parity_sq w).symm)
    subst a
    refine ⟨(w,⟨z,hz⟩),rfl,?_⟩
    intro y hy
    have hu := representative_inj (g := y.1) (h := w) (z := y.2) (w := ⟨z,hz⟩) hy.symm
    exact Prod.ext hu.1 hu.2
  · rintro ⟨⟨g,z⟩,rfl,_⟩
    exact ⟨representative_special ε g z,representative_normalizes g z⟩

theorem transports_iff (g : SignedPerm (Axis t s r A)) (z : Torus t s r A)
    (x y : SignedPerm (Axis t s r A)) :
    transports (representative g z) x y ↔ y = g * x := by
  have he (i j : LinesOf t s r A) :
      representative g z (inl i) (inl j) ≠ 0 ↔ onLines g i = j := by
    change matrix _ z.val i j ≠ 0 ↔ _
    simp [matrix_apply,left_ne_zero_of_mul_eq_one (z.property i)]
  simp only [transports,he]
  rw [← onLines_injective.eq_iff,map_mul]
  exact ⟨fun h ↦ (Equiv.ext h).symm,fun h i ↦ (DFunLike.congr_fun h i).symm⟩

/-- The integral part cuts out *exactly* the two signed blocks in the
complex group. The diagonal factor is still arbitrary. -/
theorem integral_normalizer (ε : ℂ) (M : Odd (LinesOf t s r A))
    (e : B ⊕ G ≃ Axis t s r A) :
    special ε M ∧ normalizes M ∧ (∃ g, transports M 1 g ∧ preserves e g) ↔
    ∃! y : CartanB.IntegralWeyl B G × Torus t s r A,
      M = representative (block e y.1) y.2 := by
  constructor
  · rintro ⟨hs,hn,g,hg,hi⟩
    obtain ⟨⟨w,z⟩,rfl,_⟩ := (complex_normalizer ε M).mp ⟨hs,hn⟩
    rw [transports_iff,mul_one] at hg
    subst g
    obtain ⟨u,rfl,_⟩ := (full_integral e w).mp hi
    refine ⟨(u,z),rfl,?_⟩
    rintro ⟨v,k⟩ hv
    have he := representative_inj (g := block e v) (h := block e u) (z := k) (w := z) hv.symm
    exact Prod.ext (block_inj e he.1) he.2
  · rintro ⟨⟨u,z⟩,rfl,_⟩
    exact ⟨representative_special _ _ _,representative_normalizes _ _,block e u,
      (transports_iff _ _ _ _).mpr (mul_one _).symm,
      (full_integral e _).mpr ⟨u,rfl,fun _ h ↦ block_inj e h⟩⟩

end BMSZ.Counting.RealMatrix.ComplexWeyl
