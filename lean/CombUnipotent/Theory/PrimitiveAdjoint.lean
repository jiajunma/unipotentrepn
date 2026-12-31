import CombUnipotent.Theory.PrimitiveExchange

/-! # The action on annihilator blocks from the adjoint action on one-parameter subgroups -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen
open Filter Topology

namespace Annihilator

variable {R E : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
    {d : R →ₐ[ℂ] Module.End ℂ E} {I J : TwoSidedIdeal R}
variable {G : Type*} [Group G] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {t : G →* (E →L[ℂ] E)}
variable {P : Directions G R}

/-- The automorphism of the enveloping algebra induced by conjugation
by a group element, specified on the one-parameter subgroups. -/
structure Adjoint (P : Directions G R) (g : G) where
  ad : R ≃ₐ[ℂ] R
  preserves : ∀ i : P.generators, ad i ∈ P.generators
  curve : ∀ (i : P.generators) u,
    g * P.curve i u = P.curve ⟨ad i,preserves i⟩ u * g

namespace Adjoint
variable {g : G} (a : Adjoint P g)

/-- The direction identity alone forces the adjoint identity on the
entire enveloping algebra. -/
theorem intertwine [SeparatingDual ℂ E] (h : Compatible P t d) (r : R) (x : E) :
    t g (d r x) = d (a.ad r) (t g x) := by
  have hv : r ∈ Algebra.adjoin ℂ P.generators := by rw [P.span]; trivial
  revert x
  refine Algebra.adjoin_induction (motive := fun r _ ↦ ∀ x, t g (d r x) = d (a.ad r) (t g x))
    ?_ ?_ ?_ ?_ hv
  · intro r hr x
    let i : P.generators := ⟨r,hr⟩
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have H := h i x (L.comp (t g))
    have Q := h ⟨a.ad i,a.preserves i⟩ (t g x) L
    have he (u) : t g (t (P.curve i u) x) = t (P.curve ⟨a.ad i,a.preserves i⟩ u) (t g x) := by
      change (t g * t (P.curve i u)) x = (t (P.curve _ u) * t g) x
      rw [← map_mul,← map_mul,a.curve]
    simp only [ContinuousLinearMap.comp_apply,he] at H
    exact H.unique Q
  · intro c x
    rw [AlgEquiv.commutes]
    simp only [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
      map_smul,map_one]
    rfl
  · intro r s _ _ hr hs x
    simp only [map_add,LinearMap.add_apply,hr,hs]
  · intro r s _ _ hr hs x
    rw [map_mul,map_mul,map_mul]
    exact (hr _).trans (congrArg (d (a.ad r)) (hs x))

def Carries (a : Adjoint P g) (I J : TwoSidedIdeal R) : Prop :=
  ∀ r, a.ad r ∈ J ↔ r ∈ I

theorem moves [SeparatingDual ℂ E] (h : Compatible P t d)
    (k : a.Carries I J) : Moves t d g I J := by
  intro r hr
  have hs := (k (a.ad.symm r)).mp (by simpa)
  exact ⟨_,hs,fun x ↦ by simpa using (a.intertwine h (a.ad.symm r) x).symm⟩

end Adjoint
end Annihilator

end BMSZ.Theory
