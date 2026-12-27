import CombUnipotent.Analysis.SymplecticPair

/-!
# Adding reciprocal pairs in the orthogonal complement
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A J : Module.End ℝ E} {n : ℕ}

structure Family (J A : Module.End ℝ E) (n : ℕ) where
  v : Fin n × Bool → E
  w : Coord n
  nonneg : ∀ i, 0 ≤ w i
  orth : Orthonormal ℝ v
  mate : ∀ i, v (i,false) = J (v (i,true))
  eigen : ∀ p, A (v p) = exp (pm (w p.1) p.2) • v p

namespace Family
variable (P : Polar J A) (F : Family J A n)

def rest : Submodule ℝ E := (Submodule.span ℝ (Set.range F.v))ᗮ

theorem mem (x : E) : x ∈ F.rest ↔ ∀ p, ⟪F.v p,x⟫_ℝ = 0 := by
  constructor
  · intro h p
    exact (Submodule.mem_orthogonal _ _).mp h _ (Submodule.subset_span (Set.mem_range_self p))
  · intro h
    have hl : Submodule.span ℝ (Set.range F.v) ≤ (ℝ ∙ x)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h p)
    exact (Submodule.mem_orthogonal _ _).mpr fun _ hy ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hl hy)

variable [FiniteDimensional ℝ E]

theorem rank (F : Family J A n) : finrank ℝ F.rest + 2 * n = finrank ℝ E := by
  rw [add_comm]
  have h := (Submodule.span ℝ (Set.range F.v)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card F.orth.linearIndependent] at h
  simpa only [rest,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm n] using! h

omit [FiniteDimensional ℝ E] in
include P in
theorem invariant (x : E) (hx : x ∈ F.rest) : A x ∈ F.rest ∧ J x ∈ F.rest := by
  rw [F.mem] at hx
  rw [F.mem,F.mem]
  constructor
  · intro p
    rw [← P.symmetric,F.eigen,real_inner_smul_left,hx,mul_zero]
  · rintro ⟨i,b⟩
    rw [← neg_eq_zero,← P.skew]
    cases b
    · rw [F.mate,P.quarter,inner_neg_left,hx,neg_zero]
    · rw [← F.mate,hx]

def prepend (v : Fin n × Bool → E) (u : Bool → E) (p : Fin (n+1) × Bool) : E :=
  Fin.cases (u p.2) (fun i ↦ v (i,p.2)) p.1

omit [FiniteDimensional ℝ E] in
theorem prepend_orth (u : Bool → E) (hu : Orthonormal ℝ u)
    (h : ∀ b, u b ∈ F.rest) : Orthonormal ℝ (prepend F.v u) := by
  have ht (p : Fin n × Bool) (b : Bool) := (F.mem _).mp (h b) p
  rw [orthonormal_iff_ite]
  rintro ⟨i,a⟩ ⟨j,b⟩
  cases i using Fin.cases <;> cases j using Fin.cases
  · simpa [prepend] using orthonormal_iff_ite.mp hu a b
  · rename_i k
    rw [real_inner_comm]
    simp [prepend,ht,Ne.symm (Fin.succ_ne_zero k)]
  · simp [prepend,ht]
  · simpa [prepend] using orthonormal_iff_ite.mp F.orth (_,a) (_,b)

include P F in
theorem extend (h : 2 * n < finrank ℝ E) : Nonempty (Family J A (n+1)) := by
  have hn : 0 < finrank ℝ F.rest := by have := F.rank; omega
  obtain ⟨x,t,hx,h₁,ht,ha,hb⟩ := P.expanding F.rest hn
    (fun y hy ↦ (F.invariant P y hy).1) (fun y hy ↦ (F.invariant P y hy).2)
  let u := fun b : Bool ↦ if b then x else J x
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i <;> cases j <;> simp [u,h₁,P.norm,P.perp,
      show ⟪J x,x⟫_ℝ = 0 by rw [real_inner_comm,P.perp]]
  refine ⟨prepend F.v u,Fin.cons t F.w,?_,F.prepend_orth u hu ?_,?_,?_⟩
  · intro i
    cases i using Fin.cases
    · exact ht
    · exact F.nonneg _
  · rintro (_|_)
    · exact (F.invariant P x hx).2
    · exact hx
  · intro i
    cases i using Fin.cases
    · rfl
    · exact F.mate _
  · rintro ⟨i,b⟩
    cases i using Fin.cases
    · cases b
      · exact hb
      · exact ha
    · exact F.eigen (_,b)

end Family
end BMSZ.Analysis.Symplectic
