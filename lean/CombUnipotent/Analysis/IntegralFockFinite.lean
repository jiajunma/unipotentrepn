import CombUnipotent.Analysis.IntegralFockHilbert

/-! # Finite generation of source invariants over the target polynomial algebra -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial
open scoped Classical

variable {ι W : Type*} [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)]

def nullIdeal (W ι : Type*) [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)] :
    Ideal (Pol ι) := Ideal.span (Set.range (creation (V := W) (ι := ι)))

/-- The null fibre can be rotated to unit scalar multiples. For each
positive degree a single scalar whose power differs from one suffices. -/
def Null (R : Reynolds ι) (W : Type*) [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)] :
    Prop := ∀ (z : ι → ℂ), (∀ u : Coordinate W, eval z (creation u) = 0) →
      ∀ d : ℕ, 0 < d → ∃ c : ℂ, c^d ≠ 1 ∧
        ∀ p : Pol ι, R.avg p = p → eval (c • z) p = eval z p

namespace Reynolds
variable (R : Reynolds ι) [Finite ι]

theorem radical (hn : Null R W) : R.hilbert ≤ (nullIdeal W ι).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  apply Ideal.span_le.mpr
  rintro p ⟨_,hp,d,hd,hpd⟩
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  obtain ⟨c,hc,hf⟩ := hn z (fun u ↦ (mem_zeroLocus_iff.mp hz (creation u)
    (Ideal.subset_span ⟨u,rfl⟩))) d hd
  have h := hf p hp
  rw [IsHomogeneous.eval_smul hpd] at h
  by_contra he
  exact hc (mul_right_cancel₀ he (h.trans (one_mul _).symm))

theorem bounded_degrees (hn : Null R W)
    (h : MomentAction W ι) (hq : ∀ u : Coordinate W, R.avg (creation u) = creation u) :
    ∃ m : ℕ, ∀ p, R.avg p = p →
      p ∈ Submodule.span (Poly W) (↑(restrictTotalDegree ι ℂ m) : Set (Pol ι)) := by
  obtain ⟨M,hM⟩ := R.cutoff
  obtain ⟨n,hn'⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (R.radical hn)
    (Ideal.fg_of_isNoetherianRing _)
  let S := Submodule.span (Poly W) (↑(restrictTotalDegree ι ℂ (n*M)) : Set (Pol ι))
  have : IsScalarTower ℂ (Poly W) (Pol ι) := by
    constructor
    intro c p x
    rw [Algebra.smul_def c p,mul_smul]
    exact h.scalar_smul c _
  have hs (d : ℕ) (p : Pol ι) (hp : p.IsHomogeneous d) (hf : R.avg p = p) : p ∈ S := by
    induction d using Nat.strong_induction_on generalizing p with
    | ind d ih =>
      by_cases hd : d ≤ n*M
      · exact Submodule.subset_span ((mem_restrictTotalDegree _ _ _).mpr
          ((degree_le hp).trans hd))
      have hk := hn' (hM n d (lt_of_not_ge hd) p hp hf)
      apply R.piece hp hf hk (S.restrictScalars ℂ)
      rintro g ⟨u,rfl⟩
      refine ⟨2,h.homogeneous u,hq u,?_⟩
      intro m x he hx hx'
      have hy := S.smul_mem (MvPolynomial.X (R := ℂ) u) (ih m (by omega) x hx hx')
      rw [Algebra.smul_def] at hy
      exact hy
  refine ⟨n*M,fun p hp ↦ ?_⟩
  rw [← decompose p]
  exact S.sum_mem fun i _ ↦ hs i _ (homogeneousComponent_isHomogeneous i p)
    (R.component_fixed hp i)

theorem finite (hn : Null R W)
    (h : MomentAction W ι) (hq : ∀ u : Coordinate W, R.avg (creation u) = creation u) :
    ∃ s : Finset (Pol ι), ∀ p, R.avg p = p → p ∈ Submodule.span (Poly W) (s : Set (Pol ι)) := by
  obtain ⟨m,hm⟩ := R.bounded_degrees hn h hq
  have : IsScalarTower ℂ (Poly W) (Pol ι) := by
    constructor
    intro c p x
    rw [Algebra.smul_def c p,mul_smul]
    exact h.scalar_smul c _
  obtain ⟨s,hs⟩ := Submodule.FG.of_finite (N := restrictTotalDegree ι ℂ m)
  refine ⟨s,fun p hp ↦ ?_⟩
  have he := hm p hp
  rwa [← hs,Submodule.span_span_of_tower] at he

end Reynolds
end BMSZ.Analysis.SectionTen.Moment.Fock
