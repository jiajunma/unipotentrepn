import CombUnipotent.Theory.MixedBoundNormalSparse

/-! # A finite encoding for monomials with few unbounded exponents -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {r d N n : ℕ}


abbrev Labels (r d N : ℕ) := Fin r → Fin (N+1) ⊕ Fin d

abbrev Code (r d N n : ℕ) := Labels r d N × (Fin d → Fin (n+1))

def decoded (c : Code r d N n) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦
    Sum.elim (fun j ↦ j.val) (fun l ↦ (c.2 l).val) (c.1 i))

abbrev Large (N : ℕ) (m : Fin r →₀ ℕ) := {i : Fin r // N < m i}

theorem encodable (m : Fin r →₀ ℕ) (hm : Finsupp.degree m ≤ n)
    (h : Fintype.card (Large N m) ≤ d) : ∃ c : Code r d N n, decoded c = m := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Large N m) ≤ Fintype.card (Fin d) by simpa using h)
  let b : Large N m → Fin (n+1) := fun i ↦
    ⟨m i.val,Nat.lt_succ_of_le ((Finsupp.le_degree i.val m).trans hm)⟩
  let u : Labels r d N := fun i ↦
    if hi : N < m i then Sum.inr (f ⟨i,hi⟩) else Sum.inl ⟨m i,by omega⟩
  refine ⟨(u,Function.extend f b (fun _ ↦ 0)),Finsupp.ext fun i ↦ ?_⟩
  change Sum.elim (fun j : Fin (N+1) ↦ j.val)
    (fun l ↦ (Function.extend f b (fun _ ↦ 0) l).val) (u i) = m i
  by_cases hi : N < m i
  · simp only [u,dite_eq_left hi,Sum.elim_inr,f.injective.extend_apply,b]
  simp only [u,dite_eq_right hi,Sum.elim_inl]

theorem large_embedding (m : Fin r →₀ ℕ) (h : d < Fintype.card (Large N m)) :
    ∃ s : Fin (d+1) ↪ Fin r, ∀ i ∈ Set.range s, N < m i := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d+1)) ≤ Fintype.card (Large N m) by
      rw [Fintype.card_fin]
      omega)
  refine ⟨⟨fun i ↦ (f i).val,fun _ _ h ↦ f.injective (Subtype.ext h)⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (f i).prop

end BMSZ.Theory.MixedBound
