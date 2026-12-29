import CombUnipotent.Symmetric.MarkedGenuineBlocks

/-! # Which pairs of numbered tori support the two families? -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open BMSZ.TypeA BMSZ.Orbit Roots Standard.UnitaryBlocks
open scoped Classical

variable {xs : DualPart} {cv : Bool} {z : Signs}

theorem pair_iff (hz : z.1 + z.2 = xs.sum)
    (ob : S (Bad xs cv)) (og : S (Good xs cv))
    (Cb : CompactChoice (Bad xs cv)) (Cg : CompactChoice (Good xs cv))
    {wb : Fin (Bad xs cv) → ℤ} {wg : Fin (Good xs cv) → ℤ}
    (hb : Coset (goodBit xs.sum (unitaryLabel cv)) wb)
    (hg : Coset (1 - goodBit xs.sum (unitaryLabel cv)) wg)
    (x : Marked (Bad xs cv)) (y : Marked (Good xs cv)) :
    (x.combined y = z ∧
      Nonempty (x.unitaryParameters (badTag cv xs).1 ob (Cb x) wb) ∧
      Nonempty (y.unitaryParameters (goodTag cv xs z).1 og (Cg y) wg)) ↔
    URelevant cv xs z ∧ x.perfect ∧ y.profile.signature = (goodTag cv xs z).2 := by
  constructor
  · rintro ⟨he, ⟨γ⟩, ⟨δ⟩⟩
    obtain ⟨hr, hp, _, hs⟩ := signatures_of_families ob og Cb Cg hz hb hg he γ δ
    exact ⟨hr, hp, hs⟩
  · rintro ⟨hr, hp, hs⟩
    obtain ⟨hb', hg'⟩ := unitary_blocks hr x y ob og (Cb x) (Cg y) wb wg hb hg
    refine ⟨(split_signature hp y).mpr ?_, (x.unitary_family_iff ..).mpr (hb'.mpr hp),
      (y.unitary_family_iff ..).mpr hg'⟩
    obtain ⟨_, h₁, h₂⟩ := (unitary_relevance_iff ..).mp hr
    simpa only [Bad, block_size] using
      (show badSize cv xs / 2 ≤ z.1 ∧ badSize cv xs / 2 ≤ z.2 ∧
        y.profile.signature = TypeA.residual z (badSize cv xs / 2) from ⟨h₁, h₂, hs⟩)

/-- At odd ordinary ambient rank the bad factor genuinely uses the cover. -/
theorem odd_ordinary (ho : xs.sum % 2 = 1) (x : Marked (Bad xs false))
    (o : S (Bad xs false)) (C : Fin (Bad xs false) → Fin (Bad xs false) → Prop)
    (w : Fin (Bad xs false) → ℤ) (h : Coset (goodBit xs.sum (unitaryLabel false)) w) :
    (badTag false xs).1 = true ∧
      (Nonempty (Unique (x.Genuine (x.shifted true false o C w))) ↔ x.perfect) := by
  have ht : (badTag false xs).1 = true := by simp [badTag, ho]
  refine ⟨ht, ?_⟩
  simpa only [unitaryParameters, unitaryFamily, ht, ite_true] using
    (bad_family (xs := xs) (cv := false) x o C w h)

theorem odd_genuine (ho : xs.sum % 2 = 1) (x : Marked (Bad xs true))
    (o : S (Bad xs true)) (C : Fin (Bad xs true) → Fin (Bad xs true) → Prop)
    (w : Fin (Bad xs true) → ℤ) (h : Coset (goodBit xs.sum (unitaryLabel true)) w) :
    ¬Nonempty (x.Genuine (x.shifted true false o C w)) := by
  intro he
  have h' : Nonempty (x.unitaryParameters (badTag true xs).1 o C w) := he
  have hc := (x.unitary_family_iff _ _ _ _).mp h'
  rw [unitary_test _ _ _ _ _ h, bad_tag_bit] at hc
  exact (odd_cover_excluded ho (0, 0)).2 ⟨x, hc.resolve_left (by simp)⟩

theorem empty_genuine (x : Marked 0) (w : Fin 0 → ℤ) : Nonempty (Unique (x.Genuine w)) := by
  let e := (x.genuineEquiv w).trans (x.unitaryLayout.labels
    (w := w - 1) ⟨fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩)
  exact ⟨e.unique⟩

end BMSZ.Counting.Symmetric.Marked
