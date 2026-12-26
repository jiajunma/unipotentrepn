import CombUnipotent.Cell.Choice

/-! # Exhausting the nonempty diagonal cases of Proposition 8.3 -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open SignedPerm Paired OAI.Saxl Diagonal Orbit DualPart

variable {n : ℕ} {μ δ : YoungDiagram} {xs : DualPart}

open Analysis (Kind)
variable {s : Kind} {γ : RootType}

theorem exists_signs (hn : n ≠ 0) (i : Branch) :
    ∃ e : Letters n → Bool, branch (2*n) #(univ.filter fun a ↦ e a = true) = i := by
  by_cases h : branch (2*n) 0 = i
  · exact ⟨fun _ ↦ false,by simpa using h⟩
  let a : Letters n := (⟨0,Nat.pos_of_ne_zero hn⟩,false)
  refine ⟨fun j ↦ decide (j = a),?_⟩
  have he : branch (2*n) 1 = i := by
    have ht := branch_change (2*n) 0
    cases i <;> cases h₀ : branch (2*n) 0 <;> cases h₁ : branch (2*n) 1 <;>
      simp [h₀,h₁] at *
  have ha : univ.filter (fun j ↦ decide (j = a) = true) = {a} := by ext; simp
  rw [ha,card_singleton,he]

theorem on_bad (h : DualOrbit xs (root s)) (i : Branch) (P : Pair)
    (ht : (Bpart xs s).truncated P = 1) (ho : Bad.odd s = false) (hn : P.1.card ≠ 0) :
    ∃ r, branch (nb xs s) r = i ∧
      SplitAt (Bpart xs s) (diagram (glRaw [] (bad xs s)) (glRaw_sorted _ _)) P.1 r i := by
  rw [B_truncated h] at ht
  split at ht
  · next he =>
    subst P
    obtain ⟨e,he⟩ := exists_signs hn i
    have hdr : 2*(Bad.shapes (badDiagram h)).1.card = nb xs s :=
      (Bad.even_half (Bad.uniform h.gl_sorted (Bad.valid_gl h)) ho).2.trans (card_diagram h.gl_sorted)
    rw [hdr] at he
    exact ⟨_,he,he ▸ badSplit h ho e⟩
  · contradiction

theorem even_diagonal (h : OrbitInput xs γ) (w : Selected xs γ) (ho : fullGroup γ = false)
    (he : (shapes xs γ w.val).1 = (shapes xs γ w.val).2)
    (hn : (shapes xs γ w.val).1.card ≠ 0) :
    γ = .M ∧ w.val = ∅ ∧ primitivePairs xs .M = ∅ := by
  cases γ with
  | M =>
    have hp := (diagonal_M h.parity w.prop).mp he
    exact ⟨rfl,subset_empty.mp (hp ▸ mem_powerset.mp w.prop),hp⟩
  | D =>
    by_cases hx : xs = []
    · subst xs
      rw [D_empty h w] at hn
      exact (hn ((empty_card _).mpr rfl)).elim
    have hv := left_higher_D h hx w.val w.val
    rw [he] at hv
    exact (lt_irrefl _ hv).elim
  | _ => contradiction

theorem on_good (h : OrbitInput xs γ) (P : Pair)
    (ht : (goodComponent xs γ).truncated P = 1) (ho : fullGroup γ = false)
    (he : P.1 = P.2) (hn : P.1.card ≠ 0) :
    SplitAt (goodComponent xs γ) (diagram xs h.sorted) P.1 0 (goodBranch xs) := by
  rw [good_truncated h] at ht
  have hc : occurs xs γ P := by by_contra hc; rw [ite_eq_right hc] at ht; contradiction
  obtain ⟨w,hw⟩ := hc
  rw [SameLabel,ite_eq_right (by simp [ho]),same_unordered,
    show P.swap = P from Prod.ext he.symm he,or_self] at hw
  subst P
  obtain ⟨rfl,hw,hp⟩ := even_diagonal h w ho he hn
  rw [hw]
  exact metaSplit h hp

end

end BMSZ.Counting.Symbols
