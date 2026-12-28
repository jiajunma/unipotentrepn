import CombUnipotent.Theory.MixedBoundNormalTruncated

/-! # Ordering monomials by total degree and then lexicographically -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {r : ℕ}


def priority (m : Fin r →₀ ℕ) : ℕ ×ₗ Lex (Fin r → ℕ) :=
  toLex (Finsupp.degree m,toLex (fun i ↦ m i))

theorem priority_injective : Function.Injective (priority (r := r)) := by
  intro m n h
  exact Finsupp.ext (congrFun (congrArg (fun t ↦ ofLex (ofLex t).2) h))

theorem priority_mono {m n : Fin r →₀ ℕ} (h : priority m ≤ priority n) :
    Finsupp.degree m ≤ Finsupp.degree n :=
  Prod.Lex.monotone_fst _ _ h

theorem priority_shift (x : Fin r →₀ ℕ) {m n : Fin r →₀ ℕ}
    (h : priority m < priority n) : priority (x+m) < priority (x+n) := by
  rw [priority,priority,Prod.Lex.lt_iff] at h ⊢
  simp only [ofLex_toLex,map_add] at h ⊢
  rcases h with h|⟨h,h'⟩
  · exact Or.inl (Nat.add_lt_add_left h _)
  exact Or.inr ⟨congrArg (Finsupp.degree x + ·) h,add_lt_add_right h' (toLex (fun i ↦ x i))⟩

theorem bounded_finite (n : ℕ) : {m : Fin r →₀ ℕ | Finsupp.degree m ≤ n}.Finite := by
  apply (Set.finite_range (exponent (r := r) n)).subset
  intro m hm
  exact ⟨fun i ↦ ⟨m i,Nat.lt_succ_of_le ((Finsupp.le_degree i m).trans hm)⟩,
    Finsupp.ext fun _ ↦ rfl⟩

theorem bounded_induction (n : ℕ) (P : (Fin r →₀ ℕ) → Prop)
    (step : ∀ m, Finsupp.degree m ≤ n → (∀ x, priority x < priority m → P x) → P m) :
    ∀ m, Finsupp.degree m ≤ n → P m := by
  by_contra! ha
  obtain ⟨m,hm,hf⟩ := ha
  let S := {x : Fin r →₀ ℕ | Finsupp.degree x ≤ n ∧ ¬ P x}
  have ht : S.Finite := (bounded_finite n).subset (fun _ hz ↦ hz.1)
  obtain ⟨w,hwt,hw'⟩ := ht.toFinset.exists_min_image priority ⟨m,ht.mem_toFinset.mpr ⟨hm,hf⟩⟩
  have hw := ht.mem_toFinset.mp hwt
  apply hw.2
  apply step w hw.1
  intro x hx
  by_contra h
  exact hx.not_ge (hw' x (ht.mem_toFinset.mpr ⟨(priority_mono hx.le).trans hw.1,h⟩))

end BMSZ.Theory.MixedBound
