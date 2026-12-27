import CombUnipotent.Analysis.IntegralGoodTerm

/-! # Finite generation from the eventual step condition of (8.1) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module

variable {V X : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] (F : Layers V X)

/-- Degree-preserving operators are allowed in the eventual generation
condition. Their symbols in the next homogeneous quotient vanish. -/
def Generated (N : ℕ) : Prop :=
  ∀ n ≥ N, F.space (n+1) ≤ F.space n ⊔ Submodule.span ℂ
    {y | ∃ (a : Coordinate V) (x : X), x ∈ F.space n ∧ F.act a x = y}

variable {F} {N : ℕ}

theorem Generated.propagate (hg : F.Generated N) (S : Submodule (Poly V) F.Gr)
    (h : ∀ n ≤ N, ∀ x, F.term n x ∈ S) (n : ℕ) (x : F.space n) :
    F.term n x ∈ S := by
  induction n with
  | zero => exact h 0 (Nat.zero_le _) x
  | succ n ih =>
    by_cases hn : n+1 ≤ N
    · exact h _ hn x
    let M := ((S.restrictScalars ℂ).comap (F.term (n+1))).map (F.space (n+1)).subtype
    have hm : F.space (n+1) ≤ M := by
      refine le_trans (hg n (by omega)) (sup_le ?_ (Submodule.span_le.mpr ?_))
      · intro y hy
        exact ⟨⟨y,F.mono (Nat.le_succ n) hy⟩,show F.term (n+1) _ ∈ S from
          (F.term_zero n ⟨y,F.mono (Nat.le_succ n) hy⟩ hy).symm ▸ S.zero_mem,rfl⟩
      rintro _ ⟨a,y,hy,rfl⟩
      refine ⟨⟨_,F.step a n y hy⟩,?_,rfl⟩
      change F.term (n+1) ⟨_,F.step a n y hy⟩ ∈ S
      rw [F.term_act n ⟨y,hy⟩ a]
      exact S.smul_mem _ (ih _)
    obtain ⟨z,hz,he⟩ := hm x.prop
    obtain rfl : z = x := Subtype.ext he
    exact hz

theorem Generated.finite (hg : F.Generated N) (hf : ∀ n, FiniteDimensional ℂ (F.space n)) :
    Module.Finite (Poly V) F.Gr := by
  let A := fun n ↦ (F.term n).range
  have ha := Submodule.fg_finset_sup (Finset.range (N+1)) A
    (fun n _ ↦ Submodule.fg_range (F.term n))
  obtain ⟨s,hf,hs⟩ := Submodule.fg_def.mp ha
  let S := Submodule.span (Poly V) s
  have h : ∀ n ≤ N, ∀ x, F.term n x ∈ S := by
    intro n hn x
    apply Submodule.span_le_restrictScalars ℂ (Poly V) s
    rw [hs]
    exact (Finset.le_sup (f := A) (Finset.mem_range.mpr (show n < N+1 by omega)))
      (show F.term n x ∈ A n from ⟨x,rfl⟩)
  refine ⟨Submodule.fg_def.mpr ⟨s,hf,eq_top_iff.mpr ?_⟩⟩
  intro x _
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  obtain ⟨m,hm⟩ := z.prop.2
  rw [F.expand z m hm]
  exact S.sum_mem fun n _ ↦ hg.propagate S h n _

open QuotientDual
variable {K D I : Type*} [Group K] [Group D] [Fintype I]
  [TopologicalSpace X] {P : Paths V D I} {i : K →* D} {t : D → X →L[ℂ] X}

theorem Generated.good (hg : F.Generated N)
    (ho : ∀ x, t 1 x = x) (hm : ∀ g h x, t (g*h) x = t g (t h x))
    (hd : ∃ A : Differential P t, A.act = F.act)
    (hs : ∀ n k x, x ∈ F.space n → t (i k) x ∈ F.space n)
    (hf : ∀ n, FiniteDimensional ℂ (F.space n))
    (he : ∀ x, FiniteOrbit i t x → ∃ n, x ∈ F.space n) : Good P i t F :=
  ⟨ho,hm,hd,hs,hf,he,hg.finite hf⟩

end BMSZ.Analysis.SectionTen.Moment.Layers
