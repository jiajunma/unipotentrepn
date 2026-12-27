import CombUnipotent.Theory.FineExteriorMass
import CombUnipotent.Theory.GeneralLinearUnitaryData

/-! # The compact real Levi in the coordinates of Counting (2.4) -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard block signDet Piece realCharacter)
open Matrix TypeA
variable {b : DualPart} {hb : b.SortedGE} {I : Type} [LinearOrder I] [Fintype I]

/-- Number the standard coordinates by the slots of the Levi. -/
def label (e : I ≃ Slots b) (i : I) := (e i).1

/-- The fiber over a Levi block is the original list of coordinates in it. -/
def fiber (e : I ≃ Slots b) (j : Fin b.length) :
    Piece b j ≃ {i // label e i = j} :=
  Equiv.ofBijective (fun k ↦ ⟨e.symm ⟨j,k⟩, by simp [label]⟩) (by
    constructor
    · intro k l hkl
      have h : e.symm ⟨j,k⟩ = e.symm ⟨j,l⟩ := congrArg Subtype.val hkl
      simpa using e.symm.injective h
    · intro i
      have h : (e i.val).1 = j := i.property
      obtain ⟨k,hk⟩ : ∃ k, (⟨j,k⟩ : Slots b) = e i.val := by
        generalize e i.val = u at h ⊢
        subst j
        exact ⟨u.2,rfl⟩
      refine ⟨k,Subtype.ext ?_⟩
      change e.symm ⟨j,k⟩ = i.val
      rw [hk,e.symm_apply_apply])

omit [LinearOrder I] in
/-- The integer used in Counting to label a fine K-type equals the sum of
the sizes of the trivial blocks. -/
theorem label_position (e : I ≃ Slots b) (p : AR (diagram b hb)) :
    (position (label e) (fun j ↦ p.sign j)).val =
      ∑ j : Fin b.length, if p.sign j then 0 else b.get j := by
  rw [position_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fintype.card_congr (fiber e j),Fintype.card_fin]

/-- Orthogonal elements of the real standard parabolic. -/
def Orth (q : standard b ℝ) : Prop := q.val.val.transpose = q.val.inv

/-- The inverse also belongs to the standard parabolic, so transpose
symmetry forces the lower and upper off-diagonal blocks to vanish. -/
theorem Orth.off {q : standard b ℝ} (hq : Orth q) (i k : Slots b) (h : i.1 ≠ k.1) :
    q.val.val i k = 0 := by
  rcases lt_or_gt_of_ne h with hlt|hlt
  · change q.val.val.transpose k i = 0
    rw [hq]
    exact GLUnitary.upper_inverse q.property hlt
  · exact q.property hlt

/-- On an orthogonal block, the sign of the determinant equals the
complexified determinant itself. -/
theorem Orth.character {q : standard b ℝ} (hq : Orth q) (j : Fin b.length) :
    signDet _ (block b ℝ j q) = ((block b ℝ j q).val.det : ℂ) := by
  let u := block b ℝ j q
  have ht : u.val.transpose = u.inv := by
    change (q.val.val.blockDiag' j).transpose = q.val.inv.blockDiag' j
    rw [← Matrix.blockDiag'_transpose,hq]
  have he : u.val.det * u.val.det = 1 := by
    calc
      _ = u.val.det * u.val.transpose.det := by rw [det_transpose]
      _ = 1 := by rw [ht,← det_mul,u.val_inv,det_one]
  change (if 0 < u.val.det then (1 : ℂ) else -1) = (u.val.det : ℂ)
  rcases sq_eq_one_iff.mp (show u.val.det ^ 2 = 1 by rwa [pow_two]) with h|h <;>
    norm_num [h]

/-- Matrix of the real Levi element in the compact coordinates. -/
def projected (e : I ≃ Slots b) (q : standard b ℝ) : Matrix I I ℂ :=
  .of fun i k ↦ (q.val.val (e i) (e k) : ℂ)

omit [LinearOrder I] [Fintype I] in
theorem Orth.diagonal {q : standard b ℝ} (hq : Orth q) (e : I ≃ Slots b) :
    Block (label e) (projected e q) := by
  intro i k hik
  change (q.val.val (e i) (e k) : ℂ) = 0
  rw [hq.off _ _ hik,Complex.ofReal_zero]

/-- Restriction of the actual GL inducing character, with the signs
read from the column ends of the painting. -/
theorem Orth.sign {q : standard b ℝ} (hq : Orth q)
    (e : I ≃ Slots b) (p : AR (diagram b hb)) :
    realCharacter p q = blockSign (label e) (fun j ↦ p.sign j) (projected e q) := by
  change (∏ j : Fin b.length, if p.sign j then signDet _ (block b ℝ j q) else 1) = _
  unfold blockSign
  apply Finset.prod_congr rfl
  intro j _
  split
  · rw [hq.character]
    change Complex.ofRealHom (block b ℝ j q).val.det = _
    rw [RingHom.map_det,← Matrix.det_submatrix_equiv_self (fiber e j)]
    congr 1
    ext k l
    change (q.val.val ⟨j,k⟩ ⟨j,l⟩ : ℂ) =
      (q.val.val (e (e.symm ⟨j,k⟩)) (e (e.symm ⟨j,l⟩)) : ℂ)
    simp
  · rfl

end BMSZ.Theory.FineExterior
