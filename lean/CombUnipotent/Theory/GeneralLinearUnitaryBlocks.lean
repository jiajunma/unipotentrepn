import CombUnipotent.Theory.GoodUnitary

/-! # The real and quaternionic standard parabolics in Counting, §2.4 -/

noncomputable section

namespace BMSZ.Theory.GLUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open GoodUnitary (Slots)
open Matrix

variable {K : Type} [DivisionRing K] {b : DualPart}

/-- Inverse closure over any division ring, in particular over the quaternions.
Right multiplication acts on the left vector space of rows. -/
theorem upper_inverse {ι : Type} [DecidableEq ι] [Fintype ι]
    {α : Type} [LinearOrder α] {a : ι → α} {g : GL ι K}
    (h : g.val.BlockTriangular a) : (g⁻¹ : GL ι K).val.BlockTriangular a := by
  intro i j hij
  let W : Submodule K (ι → K) := {
    carrier := {x | ∀ k, a k < a i → x k = 0}
    zero_mem' := fun _ _ ↦ rfl
    add_mem' := fun hx hy k hk ↦ by rw [Pi.add_apply,hx k hk,hy k hk,zero_add]
    smul_mem' := fun c _ hx k hk ↦ by rw [Pi.smul_apply,hx k hk,smul_zero] }
  let T : Module.End K (ι → K) := {
    toFun := g.val.vecMul
    map_add' := add_vecMul _
    map_smul' := fun c x ↦ smul_vecMul c x _ }
  have hW : ∀ x ∈ W, T x ∈ W := by
    intro x hx k hk
    change ∑ l, x l * g.val l k = 0
    apply Finset.sum_eq_zero
    intro l _
    rcases lt_or_ge (a l) (a i) with hl|hl
    · rw [hx l hl,zero_mul]
    · rw [h (hk.trans_le hl),mul_zero]
  have hi : Function.Injective (T.restrict hW) := by
    intro x y he
    exact Subtype.ext (vecMul_injective_of_isUnit g.isUnit (congrArg Subtype.val he))
  have he : Pi.single i (1 : K) ∈ W := by
    intro k hk
    exact Pi.single_eq_of_ne (fun hki : k = i ↦ by subst k; exact lt_irrefl _ hk) _
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨_,he⟩
  have hxe : x.val ᵥ* g.val = Pi.single i 1 := congrArg Subtype.val hx
  have hinv := congrArg (fun v ↦ v ᵥ* g.inv) hxe
  rw [vecMul_vecMul,g.val_inv,vecMul_one,single_one_vecMul] at hinv
  exact (congrFun hinv.symm j).trans (x.property j hij)

/-- The standard block upper triangular subgroup with the given block sizes. -/
def standard (b : DualPart) (K : Type) [DivisionRing K] : Subgroup (GL (Slots b) K) where
  carrier := {g | g.val.BlockTriangular Sigma.fst}
  one_mem' := blockTriangular_one
  mul_mem' := fun hx hy ↦ BlockTriangular.mul hx hy
  inv_mem' := fun hx ↦ upper_inverse hx

theorem standard_complex (b : DualPart) : standard b ℂ = GoodUnitary.parabolic b := by
  ext
  rfl

abbrev Piece (b : DualPart) (i : Fin b.length) := Fin (b.get i)

theorem block_mul {A B : Matrix (Slots b) (Slots b) K}
    (ha : A.BlockTriangular Sigma.fst) (hb : B.BlockTriangular Sigma.fst)
    (k : Fin b.length) :
    blockDiag' (A * B) k = blockDiag' A k * blockDiag' B k := by
  ext i j
  rw [blockDiag'_apply,Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single k]
  · rfl
  · intro l _ hne
    apply Finset.sum_eq_zero
    intro s _
    rcases lt_or_gt_of_ne hne with h|h
    · rw [ha (i := ⟨k,i⟩) (j := ⟨l,s⟩) h,zero_mul]
    · rw [hb (i := ⟨l,s⟩) (j := ⟨k,j⟩) h,mul_zero]
  · simp

/-- The diagonal blocks are invertible, and define the Levi projection. -/
def block (b : DualPart) (K : Type) [DivisionRing K] (i : Fin b.length) :
    standard b K →* GL (Piece b i) K where
  toFun g := {
    val := blockDiag' g.val.val i
    inv := blockDiag' g.val.inv i
    val_inv := by
      rw [← block_mul (B := g.val.inv) g.property (upper_inverse g.property),g.val.val_inv,blockDiag'_one]
      rfl
    inv_val := by
      rw [← block_mul (A := g.val.inv) (upper_inverse g.property) g.property,g.val.inv_val,blockDiag'_one]
      rfl }
  map_one' := by
    apply Units.ext
    change blockDiag' (1 : Matrix (Slots b) (Slots b) K) i = 1
    rw [blockDiag'_one]
    rfl
  map_mul' g h := Units.ext (block_mul g.property h.property i)

theorem block_apply (g : standard b K) (i : Fin b.length) (j l : Piece b i) :
    (block b K i g).val j l = g.val.val ⟨i,j⟩ ⟨i,l⟩ := rfl

abbrev Levi (b : DualPart) (K : Type) [DivisionRing K] :=
  ∀ i : Fin b.length, GL (Piece b i) K

def project (b : DualPart) (K : Type) [DivisionRing K] :
    standard b K →* Levi b K :=
  MonoidHom.pi fun i ↦ block b K i

/-- Every tuple of invertible matrices occurs as the diagonal blocks of
an element of the standard parabolic. -/
theorem project_surjective (b : DualPart) (K : Type) [DivisionRing K] :
    Function.Surjective (project b K) := by
  intro g
  let A : GL (Slots b) K := {
    val := blockDiagonal' fun i ↦ (g i).val
    inv := blockDiagonal' fun i ↦ (g i).inv
    val_inv := by
      rw [← blockDiagonal'_mul]
      simp only [Units.val_inv]
      exact blockDiagonal'_one
    inv_val := by
      rw [← blockDiagonal'_mul]
      simp only [Units.inv_val]
      exact blockDiagonal'_one }
  have hA : A ∈ standard b K := by
    intro i j hij
    exact blockDiagonal'_apply_ne (fun j ↦ (g j).val) i.2 j.2 (ne_of_gt hij)
  refine ⟨⟨A,hA⟩,?_⟩
  funext i
  apply Units.ext
  exact congrFun (blockDiag'_blockDiagonal' (fun j ↦ (g j).val)) i

end BMSZ.Theory.GLUnitary
