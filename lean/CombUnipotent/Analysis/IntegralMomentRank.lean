import CombUnipotent.Analysis.IntegralMomentMinor

/-! # The strict rank gap for all smaller quaternionic summands -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit
open scoped Classical

namespace Moment
open LinearMap Module

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

variable {s : Kind} {xs : DualPart} {n : ℕ}
  {x : Module.End ℂ V} [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem doubled_rank (h : Good s xs n) (hs : quaternionic s)
    (hp : Partition (orthogonal s) xs) (hx : HasColumns x (doubledOrbit s xs n)) :
    finrank ℂ x.range = xs.sum := by
  have hq := (h.doubled_good hp).naive (Or.inr (by rwa [quaternionic_dual]))
  have he := hx 1
  rw [powerRank,pow_one] at he
  exact he.trans hq.symm

omit [FiniteDimensional ℂ V] in
theorem rank_through [FiniteDimensional ℂ W] (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V) :
    finrank ℂ (b.comp a).range ≤ finrank ℂ W :=
  (Submodule.finrank_mono (range_comp_le_range a b)).trans (finrank_range_le b)

theorem no_smaller_lift [FiniteDimensional ℂ W]
    (h : Good s xs n) (hs : quaternionic s) (hp : Partition (orthogonal s) xs)
    (hx : HasColumns x (doubledOrbit s xs n)) (hw : finrank ℂ W < xs.sum) :
    ∃ F : Poly V, ev x F = 1 ∧ ∀ (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V), ev (b.comp a) F = 0 := by
  obtain ⟨F,hF,hf⟩ := separate x
  refine ⟨F,hF,fun a b ↦ hf _ ?_⟩
  rw [doubled_rank h hs hp hx]
  exact (rank_through a b).trans_lt hw

end Moment

end BMSZ.Analysis.SectionTen
