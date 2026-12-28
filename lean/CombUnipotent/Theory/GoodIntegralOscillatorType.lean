import CombUnipotent.Theory.GoodIntegralOscillatorUnitary

/-! # Only a nonzero restriction to each irreducible compact subspace is needed -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

namespace Functional

variable (D : Functional Ω)

def StableSpace (E : Submodule ℂ (Space Ω)) : Prop :=
  ∀ k : R.native.K, ∀ x ∈ E, residual Ω k.val x ∈ E

/-- A test on one compact type at a time. It quantifies over actual
irreducible subspaces, even if several copies have the same label. -/
def Sees : Prop :=
  ∀ E : Submodule ℂ (Space Ω), FiniteDimensional ℂ E → E ≠ ⊥ → StableSpace E →
    (∀ F : Submodule ℂ (Space Ω), F ≤ E → StableSpace F → F = ⊥ ∨ F = E) →
    ∃ x ∈ E, D.value x ≠ 0

theorem sees_subspace (h : D.Sees) (E : Submodule ℂ (Space Ω))
    [FiniteDimensional ℂ E] (hn : E ≠ ⊥) (hs : StableSpace E) :
    ∃ x ∈ E, D.value x ≠ 0 := by
  by_cases hm : ∀ F : Submodule ℂ (Space Ω), F ≤ E → StableSpace F → F = ⊥ ∨ F = E
  · exact h E inferInstance hn hs hm
  push Not at hm
  obtain ⟨F,hf,hfs,hfn,hne⟩ := hm
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le hf
  obtain ⟨x,hx,hx'⟩ := sees_subspace h F hfn hfs
  exact ⟨x,hf hx,hx'⟩
termination_by Module.finrank ℂ E
decreasing_by exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hf hne)

def orbitSpan (x : Space Ω) :=
  Submodule.span ℂ (Set.range fun k : R.native.K ↦ residual Ω k.val x)

theorem orbit_stable (x : Space Ω) : StableSpace (orbitSpan x) := by
  intro k y hy
  change y ∈ Submodule.span ℂ _ at hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a,rfl⟩ := h
    apply Submodule.subset_span
    refine ⟨k*a,?_⟩
    simp only [Subgroup.coe_mul,map_mul]
    rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ c h₁

theorem detects (h : D.Sees) : D.Detects := by
  intro v hf he
  let x := proj (Symplectic.source Ω) v
  have hv : orbitSpan x ≤ D.value.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact he k
  have hx : x ∈ orbitSpan x :=
    Submodule.subset_span ⟨1,by simp⟩
  by_contra hn
  have hn' : orbitSpan x ≠ ⊥ := by
    intro hz
    rw [hz,Submodule.mem_bot] at hx
    exact hn ((Submodule.Quotient.mk_eq_zero _).mp hx)
  have : FiniteDimensional ℂ (orbitSpan x) := hf
  obtain ⟨z,hz,hz'⟩ := D.sees_subspace h _ hn' (orbit_stable x)
  exact hz' (hv hz)

end Functional
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
