import CombUnipotent.Cartans.RealMatrixBlocks

/-! # A bijection from standard Cartan lines onto a given paired weight basis -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change.Parts
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines FormData
variable {I : Type} [LinearOrder I] {D : FormData I} (P : Parts D)

theorem hit (i : I) (hi : D.partner i ≠ i) :
    ∃ k, i = P.baseLine k ∨ i = D.partner (P.baseLine k) ∨ i = D.real (P.baseLine k) ∨
      i = D.grade (P.baseLine k) := by
  let u : Reps D := ⟨least D i,stable D i,least_nonfixed D hi⟩
  obtain ⟨k,hk⟩ := P.base.surjective u
  have he : P.baseLine k = least D i := congrArg Subtype.val hk
  refine ⟨k,?_⟩
  rw [he]
  exact complete D i

theorem onto (i : I) (hi : D.partner i ≠ i) : ∃ x, P.index x = i := by
  obtain ⟨k,hk⟩ := P.hit i hi
  rcases k with j|(k|u)
  · rcases hk with h|h|h|h
    · exact ⟨(inl (j,false),false),h.symm⟩
    · exact ⟨(inl (j,false),true),h.symm⟩
    · exact ⟨(inl (j,true),true),h.symm⟩
    · exact ⟨(inl (j,true),false),h.symm⟩
  · have he : D.grade (P.baseLine (inr (inl k))) = P.baseLine (inr (inl k)) := P.compact _
    rw [P.plane_real,he] at hk
    rcases hk with h|h|h|h
    · exact ⟨(inr (inl k),false),h.symm⟩
    · exact ⟨(inr (inl k),true),h.symm⟩
    · exact ⟨(inr (inl k),true),h.symm⟩
    · exact ⟨(inr (inl k),false),h.symm⟩
  · have he : D.real (P.baseLine (inr (inr u))) = P.baseLine (inr (inr u)) := P.split _
    rw [D.grade_apply,he] at hk
    rcases hk with h|h|h|h
    · exact ⟨(inr (inr u),false),h.symm⟩
    · exact ⟨(inr (inr u),true),h.symm⟩
    · exact ⟨(inr (inr u),false),h.symm⟩
    · exact ⟨(inr (inr u),true),h.symm⟩

def bijection (h : ∀ i, D.partner i ≠ i) : P.Index ≃ I :=
  Equiv.ofBijective P.index ⟨P.injective,fun i ↦ P.onto i (h i)⟩

variable {i₀ : I}

omit [LinearOrder I] in
theorem residual_real (h₀ : D.partner i₀ = i₀) (hu : ∀ i, D.partner i = i → i = i₀) :
    D.real i₀ = i₀ := hu _ (by rw [← D.commute,h₀])

def augmentedBijection (h₀ : D.partner i₀ = i₀) (hu : ∀ i, D.partner i = i → i = i₀) :
    (P.Index ⊕ Unit) ≃ I := by
  refine Equiv.ofBijective (Sum.elim P.index (fun _ ↦ i₀)) ⟨?_,?_⟩
  · rintro (x|x) (y|y) h
    · exact congrArg inl (P.injective h)
    · have he : P.index x = i₀ := h
      exact (P.not_fixed x (by rw [he,h₀])).elim
    · have he : P.index y = i₀ := h.symm
      exact (P.not_fixed y (by rw [he,h₀])).elim
    · rfl
  · intro i
    by_cases h : D.partner i = i
    · exact ⟨inr (), (hu i h).symm⟩
    obtain ⟨x,hx⟩ := P.onto i h
    exact ⟨inl x,hx⟩

end BMSZ.Counting.RealMatrix.Change.Parts
