import CombUnipotent.Theory.FineCartan

/-! # A simultaneous refinement of all Levi blocks at the compact intersection -/

noncomputable section

namespace BMSZ.Theory.FineRefine
open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard Piece project)
open GLPrincipal (upper)
open Counting Counting.BlockSigns FineMatrix FineCartan
open scoped Classical Matrix

open Matrix
variable {b : DualPart} {n : ℕ}

/-- The part of the block upper triangular group which is triangular
inside every diagonal block as well. -/
def Thin (q : standard b ℝ) : Prop := project _ _ q ∈ upper b

/-- Compact elements of the refined subgroup are diagonal in the slots,
also when several blocks have the same length. -/
theorem diagonal {q : standard b ℝ} (hq : FineExterior.Orth q)
    (ht : Thin q) (i j : Slots b) (hne : i ≠ j) : q.val.val i j = 0 := by
  by_cases he : i.1 = j.1
  · obtain ⟨s,i⟩ := i
    obtain ⟨t,j⟩ := j
    change s = t at he
    subst t
    have hn : i ≠ j := fun h ↦ hne (congrArg (Sigma.mk s) h)
    rcases lt_or_gt_of_ne hn with hl|hl
    · change q.val.valᵀ ⟨s,j⟩ ⟨s,i⟩ = 0
      rw [hq]
      exact GLUnitary.upper_inverse (ht s) hl
    · exact ht s hl
  · exact hq.off i j he

theorem singleton_thin (q : standard (ones n) ℝ) : Thin q :=
  (torus n q).property

/-- Diagonal matrices are triangular both between and within the blocks. -/
theorem standard_of_diagonal {M : GL (Slots b) ℝ}
    (h : ∀ i j, i ≠ j → M.val i j = 0) : M ∈ standard b ℝ := by
  intro i j hij
  exact h i j (fun he ↦ hij.ne (congrArg Sigma.fst he.symm))

theorem thin_of_diagonal {q : standard b ℝ}
    (h : ∀ i j, i ≠ j → q.val.val i j = 0) : Thin q := by
  intro s i j hij
  apply h ⟨s,i⟩ ⟨s,j⟩
  intro he
  have hi : i = j := by simpa using he
  exact hij.ne hi.symm

variable {a : DualPart} (f : Slots b ≃ Slots a)

/-- Renumber coordinates only on the diagonal intersection, where no
order on a chain of subspaces is required. -/
def reindex : GL (Slots b) ℝ ≃* GL (Slots a) ℝ :=
  Units.mapEquiv (Matrix.reindexRingEquiv ℝ f).toMulEquiv

theorem reindex_entry (q : GL (Slots b) ℝ) (i j : Slots a) :
    (reindex f q).val i j = q.val (f.symm i) (f.symm j) := rfl

theorem reindex_orth {q : standard b ℝ} (hq : FineExterior.Orth q)
    (hm : reindex f q.val ∈ standard a ℝ) :
    FineExterior.Orth ⟨reindex f q.val,hm⟩ := by
  change (Matrix.reindex f f q.val.val)ᵀ = Matrix.reindex f f q.val.inv
  rw [Matrix.transpose_reindex,hq]

theorem reindex_diagonal {q : standard b ℝ} (hq : FineExterior.Orth q) (ht : Thin q)
    (i j : Slots a) (hne : i ≠ j) : (reindex f q.val).val i j = 0 :=
  diagonal hq ht _ _ (f.symm.injective.ne hne)

/-- Reindex a diagonal element and retain its membership in the
new standard parabolic. -/
def reorder (q : standard b ℝ) (hq : FineExterior.Orth q) (ht : Thin q) : standard a ℝ :=
  ⟨reindex f q.val,standard_of_diagonal (reindex_diagonal f hq ht)⟩

theorem reorder_orth {q : standard b ℝ} (hq : FineExterior.Orth q) (ht : Thin q) :
    FineExterior.Orth (reorder f q hq ht) := reindex_orth f hq _

theorem reorder_thin {q : standard b ℝ} (hq : FineExterior.Orth q) (ht : Thin q) :
    Thin (reorder f q hq ht) := thin_of_diagonal (reindex_diagonal f hq ht)

theorem reorder_projected (e : Fin n ≃ Slots b) (q : standard b ℝ)
    (hq : FineExterior.Orth q) (ht : Thin q) :
    FineExterior.projected (e.trans f) (reorder f q hq ht) = FineExterior.projected e q := by
  ext i j
  change ((reindex f q.val).val (f (e i)) (f (e j)) : ℂ) = (q.val.val (e i) (e j) : ℂ)
  rw [reindex_entry,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

end BMSZ.Theory.FineRefine
