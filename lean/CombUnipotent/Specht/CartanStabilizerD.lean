import CombUnipotent.Specht.SplitCharacters
import CombUnipotent.Specht.SplitDimension
import CombUnipotent.Specht.OrthogonalSplit

/-! # The type D stabilizer at zero infinitesimal character

In the real Weyl group model for a Cartan with t complex pairs, s and r
compact planes and a split lines, only the split lines act on component
characters. The real normalizer imposes one parity condition on all blocks.
-/

noncomputable section

namespace BMSZ.Counting.Wreath.TypeD
open Equiv Finset SignedPerm Paired Roots
open scoped Classical

variable (t s r : ℕ) (K : Type) [Fintype K]

abbrev Normalizer := H (Fin t) × ((SignedPerm (Fin s) × SignedPerm (Fin r)) × SignedPerm K)

def normalMap : Normalizer t s r K →*
    SignedPerm (Doubled (Fin t) ⊕ ((Fin s ⊕ Fin r) ⊕ K)) :=
  join (H _).subtype (join (join (MonoidHom.id _) (MonoidHom.id _)) (MonoidHom.id _))

abbrev realWeyl := (even _).comap (normalMap t s r K)

theorem real_parity (x : Normalizer t s r K) :
    x ∈ realWeyl t s r K ↔ parity x.2.1.1 * parity x.2.1.2 * parity x.2.2 = 1 := by
  change parity (blocks (x.1.val, blocks (blocks x.2.1, x.2.2))) = 1 ↔ _
  rw [blocks_parity, mem_even.mp (H_le x.1.prop), one_mul, blocks_parity, blocks_parity]

variable {K} {a : ℕ}

/-- All permutations of the split lines occur even if there are no compact planes. -/
theorem real_cross_iff (m : Fin a → Bool) (k : Fin (a+1)) :
    (∃ g : realWeyl t s r (Fin a), cross g.val.2.2 (standardChar k) = signChar m) ↔
      cutSize m = k := by
  refine Iff.trans ?_ (cross_iff m k)
  constructor
  · rintro ⟨g, hg⟩
    let p := g.val.2.2.π
    exact ⟨⟨permute p, mem_even.mpr (parity_permute p)⟩, hg⟩
  · rintro ⟨g, hg⟩
    refine ⟨⟨(1, (1, g.val)), (real_parity ..).mpr ?_⟩, hg⟩
    simp only [Prod.fst_one, Prod.snd_one, map_one, one_mul, mem_even.mp g.prop]

theorem real_unique_weight (χ : ComponentChar (Fin a)) :
    ∃! k : Fin (a+1), ∃ g : realWeyl t s r (Fin a), cross g.val.2.2 (standardChar k) = χ := by
  obtain ⟨m, rfl⟩ := signChar_bijective.2 χ
  exact ⟨cutSize m, (real_cross_iff t s r m _).mpr rfl,
    fun k hk ↦ ((real_cross_iff t s r m k).mp hk).symm⟩

variable (c d : ℕ)

abbrev stabilizer := (even _).comap (embed false t s r c d)

/-- Merge the two colours back into a single split block. -/
def merge : Factors false t s r c d →* Normalizer t s r (Fin c ⊕ Fin d) :=
  (MonoidHom.id _).prodMap ((MonoidHom.id _).prodMap (splitEmbedding false c d))

theorem merge_injective : Function.Injective (merge t s r c d) := by
  rintro ⟨u,v,x⟩ ⟨u',v',y⟩ h
  have he : (u, v, splitEmbedding false c d x) = (u', v', splitEmbedding false c d y) := h
  simp only [Prod.mk.injEq, (splitEmbedding_injective false c d).eq_iff] at he
  rw [he.1, he.2.1, he.2.2]

theorem merge_map (x : Factors false t s r c d) :
    normalMap t s r _ (merge t s r c d x) = embed false t s r c d x := rfl

def splitChar (c d : ℕ) : ComponentChar (Fin c ⊕ Fin d) :=
  signChar (coloring (Equiv.refl _))

/-- Intersection with the even group takes place after forming both signed blocks. -/
theorem stabilizer_iff (x : Normalizer t s r (Fin c ⊕ Fin d)) :
    (∃ y : stabilizer t s r c d, merge t s r c d y.val = x) ↔
      x ∈ realWeyl t s r _ ∧ cross x.2.2 (splitChar c d) = splitChar c d := by
  have hc : cross x.2.2 (splitChar c d) = splitChar c d ↔
      ∃ b : SignedPerm (Fin c) × SignedPerm (Fin d), blocks b = x.2.2 := by
    rw [splitChar, cross_signChar, signChar_bijective.1.eq_iff]
    change _ ↔ ∃ b, block (Equiv.refl _) b = x.2.2
    rw [block_range, ← fixes_symm]
    exact funext_iff
  rw [hc]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.prop, (y.val.2.2.1.val, y.val.2.2.2.val), rfl⟩
  · rintro ⟨he, ⟨⟨g,h⟩, hg⟩⟩
    let y : Factors false t s r c d :=
      (x.1, x.2.1, ⟨g, Subgroup.mem_top _⟩, ⟨h, Subgroup.mem_top _⟩)
    have hy : merge t s r c d y = x := Prod.ext rfl (Prod.ext rfl hg)
    exact ⟨⟨y, show merge t s r c d y ∈ realWeyl t s r _ by rw [hy]; exact he⟩, hy⟩

end BMSZ.Counting.Wreath.TypeD
