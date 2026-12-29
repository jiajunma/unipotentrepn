import CombUnipotent.Analysis.ThetaSaturation

/-! # A finite generating block stable under two commuting actions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.HarishChandra
open scoped Classical

variable {K E : Type} [Group K] [AddCommGroup E] [Module ℂ E]
  (r : K →* Module.End ℂ E)

/-- The largest invariant subspace contained in the given subspace. -/
def invariantPart (R : Submodule ℂ E) : Submodule ℂ E where
  carrier := {x | ∀ k, r k x ∈ R}
  zero_mem' k := by rw [map_zero]; exact R.zero_mem
  add_mem' hx hy k := by rw [map_add]; exact R.add_mem (hx k) (hy k)
  smul_mem' c _ hx k := by rw [map_smul]; exact R.smul_mem c (hx k)

theorem invariant_le (R : Submodule ℂ E) : invariantPart r R ≤ R := by
  intro x hx
  simpa using (show r 1 x ∈ R from hx 1)

theorem finite_block (ha : FiniteTypes r) (U : Submodule ℂ E) [FiniteDimensional ℂ U]
    (hU : ∀ k x, x ∈ U → r k x ∈ U) :
    ∃ R : Submodule ℂ E, U ≤ R ∧ FiniteDimensional ℂ R ∧
      (∀ k x, x ∈ R → r k x ∈ R) ∧
      ∀ T : Module.End ℂ E, (∀ k, Commute T (r k)) → ∀ x ∈ R, T x ∈ R := by
  obtain ⟨W,hW,hu,hs⟩ := ha.saturate U hU
  refine ⟨invariantPart r W,fun x hx k ↦ hu (hU k x hx),
    Submodule.finiteDimensional_of_le (invariant_le r W),?_,?_⟩
  · intro g x hx k
    simpa using (show r (k*g) x ∈ W from hx _)
  intro T ht x hx k
  rw [show r k (T x) = T (r k x) from DFunLike.congr_fun (ht k).symm.eq x]
  exact hs T ht _ (hx k)

end BMSZ.Theory.LeviExtension
