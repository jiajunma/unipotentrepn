import CombUnipotent.Cell.WeightBlock

/-! # Canonical nonnegative Cartan representatives and their actual signed stabilizers -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open SignedPerm Paired Roots Sum

def blockValue (p t : ℕ) : ℤ := 2*t+1+(p:ℤ)

def coords (b : Board) (m : ℕ → ℕ) (p : ℕ) : (N : ℕ) → (source b m N).K → ℤ
  | 0 => fun _ ↦ 0
  | N+1 => Sum.elim (coords b m p N) (fun _ ↦ blockValue p N)

theorem value_pos (p t : ℕ) : 0 < blockValue p t := by unfold blockValue; omega

theorem coords_bound (b : Board) (m : ℕ → ℕ) (p N : ℕ) (i : (source b m N).K) :
    0 ≤ coords b m p N i ∧ coords b m p N i < blockValue p N := by
  induction N with
  | zero => exact ⟨le_rfl,value_pos _ _⟩
  | succ N ih =>
    change (source b m N).K ⊕ Fin (m N) at i
    cases i with
    | inl j =>
      exact ⟨(ih j).1,(ih j).2.trans (show blockValue p N < blockValue p (N+1) by
        unfold blockValue; omega)⟩
    | inr j =>
      exact ⟨(value_pos p N).le,show blockValue p N < blockValue p (N+1) by
        unfold blockValue; omega⟩

theorem coords_range (b : Board) (m : ℕ → ℕ) (p N : ℕ)
    (g : SignedPerm (source b m N).K) :
    g ∈ stabilizer (coords b m p N) ↔ ∃ w, (source b m N).incl w = g := by
  induction N with
  | zero =>
    constructor
    · intro _
      obtain ⟨k,hk⟩ := empty_left (I := Fin b.k) g
      exact ⟨(1,k),hk⟩
    · intro _ i
      simp [coords]
  | succ N ih =>
    change g ∈ stabilizer (Sum.elim (coords b m p N) (fun _ : Fin (m N) ↦ blockValue p N)) ↔ _
    refine (next_stab (J := Fin (m N)) (value_pos _ _) (coords_bound b m p N) g).trans ?_
    constructor
    · rintro ⟨k,hk,q,rfl⟩
      obtain ⟨w,rfl⟩ := (ih k).mp hk
      exact ⟨(w,q),rfl⟩
    · rintro ⟨⟨w,q⟩,rfl⟩
      exact ⟨_,(ih _).mpr ⟨w,rfl⟩,q,rfl⟩

theorem source_inj (b : Board) (m : ℕ → ℕ) (N : ℕ) :
    Function.Injective (source b m N).incl := by
  induction N with
  | zero =>
    rintro ⟨g,p⟩ ⟨h,q⟩ he
    have he' : (g.val,p) = (h.val,q) := blocks_injective he
    exact Prod.ext (Subtype.ext (Prod.mk.inj he').1) (Prod.mk.inj he').2
  | succ N ih =>
    rintro ⟨g,p⟩ ⟨h,q⟩ he
    exact Prod.ext (ih (congrArg Prod.fst (blocks_injective he)))
      (congrArg SignedPerm.π (congrArg Prod.snd (blocks_injective he)))

theorem source_one (b : Board) (m : ℕ → ℕ) (N : ℕ) : (source b m N).χ = 1 := by
  induction N with
  | zero =>
    apply MonoidHom.ext
    rintro ⟨g,k⟩
    change eta g * Wreath.factor false false k = 1
    have he : eta (I := Fin 0) g = 1 := (congrArg (eta (I := Fin 0))
      (show g = (1 : H (Fin 0)) from Subtype.ext (empty_signed g.val))).trans (map_one _)
    rw [he,one_mul]
    change (1 : ℂ) * 1 = 1
    exact one_mul _
  | succ N ih =>
    apply MonoidHom.ext
    rintro ⟨g,k⟩
    change (source b m N).χ g * 1 = 1
    rw [ih]
    simp

def coordEquiv (b : Board) (m : ℕ → ℕ) (p N : ℕ) :
    (source b m N).G ≃* stabilizer (coords b m p N) :=
  (MonoidHom.ofInjective (source_inj b m N)).trans
    (MulEquiv.subgroupCongr (SetLike.ext fun g ↦ (coords_range b m p N g).symm))

end

end BMSZ.Counting.Symbols
