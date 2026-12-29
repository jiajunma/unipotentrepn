import CombUnipotent.Symmetric.MarkedBlocks
import CombUnipotent.Symmetric.MarkedStrings

/-!
# Exactly when the two unitary blocks pass the shifted coordinate tests

At a fixed ambient signature, construct a perfect bad block and the
complementary good signature. This is the numerical relevance test only.
The condition on the multiplicities of bad rows is a later step.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open BMSZ.TypeA BMSZ.Orbit Roots Standard.UnitaryBlocks
open scoped Classical

variable {b g : ℕ} {xs : DualPart} {cv : Bool} {z : Signs}

def combined (x : Marked b) (y : Marked g) : Signs :=
  (x.profile.signature.1 + y.profile.signature.1, x.profile.signature.2 + y.profile.signature.2)

theorem split_signature {x : Marked b} (hx : x.perfect) (y : Marked g) :
    x.combined y = z ↔
      b / 2 ≤ z.1 ∧ b / 2 ≤ z.2 ∧ y.profile.signature = TypeA.residual z (b / 2) := by
  rw [combined, hx.signature, Prod.ext_iff, Prod.ext_iff, TypeA.residual]
  dsimp only
  omega

theorem split_exists (hz : z.1 + z.2 = b + g) :
    (∃ (x : Marked b) (y : Marked g), x.perfect ∧ x.combined y = z) ↔
      b % 2 = 0 ∧ b ≤ 2 * min z.1 z.2 := by
  constructor
  · rintro ⟨x, y, hx, hs⟩
    obtain ⟨hp, hq, _⟩ := (split_signature hx y).mp hs
    have := hx.rank
    omega
  · rintro ⟨he, hs⟩
    obtain ⟨x, hx⟩ := (perfect_iff_even (n := b)).mpr ⟨b / 2, by omega⟩
    have hr : (TypeA.residual z (b / 2)).1 + (TypeA.residual z (b / 2)).2 = g := by
      simp only [TypeA.residual]
      omega
    obtain ⟨y, hy⟩ := (signature_iff (TypeA.residual z (b / 2))).mpr hr
    exact ⟨x, y, hx, (split_signature hx y).mpr ⟨by omega, by omega, hy⟩⟩

theorem block_size (xs : DualPart) (cv : Bool) :
    badRankA xs (unitaryLabel cv) = badSize cv xs := by
  rw [badRankA, unitary_parity, badSize]

abbrev Bad (xs : DualPart) (cv : Bool) := badRankA xs (unitaryLabel cv)
abbrev Good (xs : DualPart) (cv : Bool) := goodRankA xs (unitaryLabel cv)

abbrev CompactChoice (l : ℕ) := Marked l → Fin l → Fin l → Prop

variable (ob : S (Bad xs cv)) (og : S (Good xs cv))
  (Cb : CompactChoice (Bad xs cv)) (Cg : CompactChoice (Good xs cv))

theorem relevant_iff (hz : z.1 + z.2 = xs.sum) {wb : Fin (Bad xs cv) → ℤ}
    {wg : Fin (Good xs cv) → ℤ}
    (hb : Coset (goodBit xs.sum (unitaryLabel cv)) wb)
    (hg : Coset (1 - goodBit xs.sum (unitaryLabel cv)) wg) :
    URelevant cv xs z ↔ ∃ (x : Marked (Bad xs cv)) (y : Marked (Good xs cv)),
      x.combined y = z ∧
      x.circleTest true (x.shifted true (badTag cv xs).1 ob (Cb x) wb) ∧
      y.circleTest true (y.shifted true (goodTag cv xs z).1 og (Cg y) wg) := by
  have hr : z.1 + z.2 = Bad xs cv + Good xs cv := by
    rw [hz, Nat.add_comm (Bad xs cv), ranks_add]
  have hs := split_exists hr
  have he : (∃ (x : Marked (Bad xs cv)) (y : Marked (Good xs cv)),
      x.perfect ∧ x.combined y = z) ↔ URelevant cv xs z := by
    rw [hs, URelevant, ← block_size]
  constructor
  · intro h
    obtain ⟨x, y, hx, hy⟩ := he.mpr h
    have ht := unitary_blocks h x y ob og (Cb x) (Cg y) wb wg hb hg
    exact ⟨x, y, hy, ht.1.mpr hx, ht.2⟩
  · rintro ⟨x, y, hxy, hx, _⟩
    rw [unitary_test _ _ _ _ _ hb, bad_tag_bit] at hx
    exact he.mp ⟨x, y, hx.resolve_left (by simp), hxy⟩

theorem unitary_strings (hs : xs.SortedGE) (hz : z.1 + z.2 = xs.sum)
    (ab : Fin (Bad xs cv) → ℤ) (ag : Fin (Good xs cv) → ℤ) :
    URelevant cv xs z ↔ ∃ (x : Marked (Bad xs cv)) (y : Marked (Good xs cv)),
      x.combined y = z ∧
      x.circleTest true (x.shifted true (badTag cv xs).1 ob (Cb x)
        (stringTranslate (ob.trans (badCells hs (unitaryLabel cv))) ab)) ∧
      y.circleTest true (y.shifted true (goodTag cv xs z).1 og (Cg y)
        (stringTranslate (og.trans (goodCells hs (unitaryLabel cv))) ag)) := by
  obtain ⟨hb, hg⟩ := string_cosets hs (unitaryLabel cv) ob og ab ag
  exact relevant_iff ob og Cb Cg hz hb hg

end BMSZ.Counting.Symmetric.Marked
