import CombUnipotent.Cartans.BRepresentative
import CombUnipotent.Specht.SignedFrames

/-! # The signed and ordinary blocks of the split stabilizer in type B -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Roots Sum

variable {U V L : Type}

/-- Full signed permutations on both integral blocks, ordinary permutations on
the half-integral block. -/
def joinSplit (U V L : Type) : (SignedPerm U × SignedPerm V) × Perm L →*
    SignedPerm ((U ⊕ V) ⊕ L) :=
  blocks.comp (blocks.prodMap permute)

theorem joinSplit_injective : Function.Injective (joinSplit U V L) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ he
  have hh : (blocks x,permute p) = (blocks y,permute q) := blocks_injective he
  exact Prod.ext (blocks_injective (congrArg Prod.fst hh))
    (congrArg SignedPerm.π (congrArg Prod.snd hh))

private theorem preserves_halves (g : SignedPerm ((U ⊕ V) ⊕ L))
    (h : Split.act g (baseSplit U V L) = baseSplit U V L) :
    Wreath.Fixes (coloring (Equiv.refl _)) g.π := by
  have hs (i : (U ⊕ V) ⊕ L) : (baseSplit U V L i).half = i.isRight := by
    rcases i with (i|j)|l <;> rfl
  intro i
  change (g.π i).isRight = i.isRight
  rw [← hs,← hs]
  have he := (congrFun h.symm (g.π i)).trans (Split.at_image g (baseSplit U V L) i)
  rw [he]
  rfl

private theorem split_fixed (g : SignedPerm (U ⊕ V)) (h : SignedPerm L) :
    Split.act (blocks (g,h)) (baseSplit U V L) = baseSplit U V L ↔
      Wreath.Fixes (coloring (Equiv.refl _)) g.π ∧ ∀ l, h.ε l = 1 := by
  have hs (i : U ⊕ V) :
      baseSplit U V L (inl i) = ⟨false,i.isRight⟩ := by cases i <;> rfl
  have ht (l : L) :
      baseSplit U V L (inr l) = ⟨true,false⟩ := rfl
  rw [funext_iff,(blocks (g,h)).π.surjective.forall]
  simp only [Split.at_image]
  constructor
  · intro he
    constructor
    · intro i
      have hi := he (inl i)
      change SplitSlot.turn (g.ε i) _ = baseSplit U V L (inl (g.π i)) at hi
      rw [hs,hs] at hi
      exact congrArg SplitSlot.minus hi.symm
    · intro l
      have hl := he (inr l)
      change SplitSlot.turn (h.ε l) _ = baseSplit U V L (inr (h.π l)) at hl
      rw [ht,ht] at hl
      rcases h.signs l with h₁|h₁
      · exact h₁
      · simp [SplitSlot.turn,h₁] at hl
  · rintro ⟨hg,hh⟩ (i|l)
    · change SplitSlot.turn (g.ε i) _ = baseSplit U V L (inl (g.π i))
      rw [hs,hs]
      exact congrArg (SplitSlot.mk false) (hg i).symm
    · change SplitSlot.turn (h.ε l) _ = baseSplit U V L (inr (h.π l))
      rw [ht,ht,hh,SplitSlot.turn_one]

theorem joinSplit_range (g : SignedPerm ((U ⊕ V) ⊕ L)) :
    (∃ x, joinSplit U V L x = g) ↔ Split.act g (baseSplit U V L) = baseSplit U V L := by
  constructor
  · rintro ⟨⟨x,p⟩,rfl⟩
    exact (split_fixed (blocks x) (permute p)).mpr
      ⟨(block_range (Equiv.refl _) _).mp ⟨x,rfl⟩,fun _ ↦ rfl⟩
  · intro he
    obtain ⟨⟨a,b⟩,hh⟩ := (block_range (Equiv.refl _) _).mpr (preserves_halves g he)
    change blocks (a,b) = g at hh
    subst g
    obtain ⟨ha,hb⟩ := (split_fixed a b).mp he
    obtain ⟨x,hx⟩ := (block_range (Equiv.refl _) _).mpr ha
    change blocks x = a at hx
    have hp : permute b.π = b := SignedPerm.ext rfl (funext fun i ↦ (hb i).symm)
    exact ⟨(x,b.π),congrArg blocks (Prod.ext hx hp)⟩

end BMSZ.Counting.CartanB
