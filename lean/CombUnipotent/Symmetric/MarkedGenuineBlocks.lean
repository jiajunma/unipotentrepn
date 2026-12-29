import CombUnipotent.Symmetric.MarkedUnitaryFamilies
import CombUnipotent.Symmetric.MarkedRelevant

/-! # The two families at the actual determinant labels of Counting (6.19) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open BMSZ.TypeA BMSZ.Orbit Roots Standard.UnitaryBlocks
open scoped Classical

variable {xs : DualPart} {cv : Bool} {z : Signs}

theorem bad_family (x : Marked (Bad xs cv)) (o : S (Bad xs cv))
    (C : Fin (Bad xs cv) → Fin (Bad xs cv) → Prop) (w : Fin (Bad xs cv) → ℤ)
    (hw : Coset (goodBit xs.sum (unitaryLabel cv)) w) :
    Nonempty (Unique (x.unitaryParameters (badTag cv xs).1 o C w)) ↔ x.perfect := by
  rw [x.unitary_coset _ _ _ _ hw, bad_tag_bit]
  simp

theorem good_family (hz : URelevant cv xs z) (y : Marked (Good xs cv)) (o : S (Good xs cv))
    (C : Fin (Good xs cv) → Fin (Good xs cv) → Prop) (w : Fin (Good xs cv) → ℤ)
    (hw : Coset (1 - goodBit xs.sum (unitaryLabel cv)) w) :
    Nonempty (Unique (y.unitaryParameters (goodTag cv xs z).1 o C w)) := by
  rw [y.unitary_coset _ _ _ _ hw, good_tag_bit hz]
  left
  have := bit_lt xs.sum (unitaryLabel cv)
  omega

variable (ob : S (Bad xs cv)) (og : S (Good xs cv))
  (Cb : CompactChoice (Bad xs cv)) (Cg : CompactChoice (Good xs cv))

theorem relevant_families (hz : z.1 + z.2 = xs.sum) {wb : Fin (Bad xs cv) → ℤ}
    {wg : Fin (Good xs cv) → ℤ}
    (hb : Coset (goodBit xs.sum (unitaryLabel cv)) wb)
    (hg : Coset (1 - goodBit xs.sum (unitaryLabel cv)) wg) :
    URelevant cv xs z ↔ ∃ (x : Marked (Bad xs cv)) (y : Marked (Good xs cv)),
      x.combined y = z ∧
      Nonempty (Unique (x.unitaryParameters (badTag cv xs).1 ob (Cb x) wb)) ∧
      Nonempty (Unique (y.unitaryParameters (goodTag cv xs z).1 og (Cg y) wg)) := by
  simp only [unitary_unique]
  exact relevant_iff ob og Cb Cg hz hb hg

theorem string_families (hs : xs.SortedGE) (hz : z.1 + z.2 = xs.sum)
    (ab : Fin (Bad xs cv) → ℤ) (ag : Fin (Good xs cv) → ℤ) :
    URelevant cv xs z ↔ ∃ (x : Marked (Bad xs cv)) (y : Marked (Good xs cv)),
      x.combined y = z ∧
      Nonempty (Unique (x.unitaryParameters (badTag cv xs).1 ob (Cb x)
        (stringTranslate (ob.trans (badCells hs (unitaryLabel cv))) ab))) ∧
      Nonempty (Unique (y.unitaryParameters (goodTag cv xs z).1 og (Cg y)
        (stringTranslate (og.trans (goodCells hs (unitaryLabel cv))) ag))) := by
  simp only [unitary_unique]
  exact unitary_strings ob og Cb Cg hs hz ab ag

theorem signatures_of_families (hz : z.1 + z.2 = xs.sum) {wb : Fin (Bad xs cv) → ℤ}
    {wg : Fin (Good xs cv) → ℤ}
    (hb : Coset (goodBit xs.sum (unitaryLabel cv)) wb)
    (hg : Coset (1 - goodBit xs.sum (unitaryLabel cv)) wg)
    {x : Marked (Bad xs cv)} {y : Marked (Good xs cv)} (hxy : x.combined y = z)
    (γ : x.unitaryParameters (badTag cv xs).1 ob (Cb x) wb)
    (δ : y.unitaryParameters (goodTag cv xs z).1 og (Cg y) wg) :
    URelevant cv xs z ∧ x.perfect ∧
      x.profile.signature = (badTag cv xs).2 ∧ y.profile.signature = (goodTag cv xs z).2 := by
  have hx := (x.unitary_family_iff _ _ _ _).mp ⟨γ⟩
  have hy := (y.unitary_family_iff _ _ _ _).mp ⟨δ⟩
  have hr := (relevant_iff ob og Cb Cg hz hb hg).mpr ⟨x, y, hxy, hx, hy⟩
  have hp := (unitary_blocks hr x y ob og (Cb x) (Cg y) wb wg hb hg).1.mp hx
  refine ⟨hr, hp, ?_, ?_⟩
  · simpa only [badTag, Bad, block_size] using hp.signature
  · simpa only [goodTag, Bad, block_size] using ((split_signature hp y).mp hxy).2.2

end BMSZ.Counting.Symmetric.Marked
