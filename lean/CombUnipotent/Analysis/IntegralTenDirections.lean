import CombUnipotent.Analysis.IntegralTenNonzero

/-! # Canonical infinitesimal generators on the subquotients in Lemma 10.8 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}

/-- Fix each generator and the group path realizing it together.
This convention is shared by all subquotients. -/
structure Directions (G R : Type*) [Ring R] [Algebra ℂ R] where
  generators : Set R
  curve : generators → ℝ → G
  span : Algebra.adjoin ℂ generators = ⊤

def Compatible (D : Directions G R) (t : G →* (X →L[ℂ] X))
    (d : R →ₐ[ℂ] Module.End ℂ X) : Prop :=
  ∀ r : D.generators, ∀ (x : X) (L : X →L[ℂ] ℂ),
    HasDerivAt (fun u ↦ L (t (D.curve r u) x)) (L (d r x)) 0

variable {D : Directions G R}

theorem Compatible.derived (h : Compatible D t d) : Derived t d := by
  apply top_unique
  conv_lhs => rw [← D.span]
  exact Algebra.adjoin_mono fun r hr ↦ ⟨D.curve ⟨r,hr⟩,h ⟨r,hr⟩⟩

theorem Compatible.subquotient [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    (h : Compatible D t d) (hs : Stable t d) (M S : Invariant t) :
    Compatible D (onLayer M S) (action hs M S) := by
  intro r y L
  obtain ⟨x,rfl⟩ := (over M S).mkQ_surjective y
  obtain ⟨f,hf⟩ := StrongDual.exists_extension M.val (L.comp (over M S).mkQL)
  have he (u : ℝ) : f (t (D.curve r u) x.val) =
      L (onLayer M S (D.curve r u) ((over M S).mkQ x)) :=
    hf (restricted t M.val M.prop.2 (D.curve r u) x)
  have he' : f (d r x.val) = L (action hs M S r ((over M S).mkQ x)) := hf (onSub hs M r x)
  simpa only [he,he'] using h r x.val f

theorem Compatible.unique [SeparatingDual ℂ X] {e : R →ₐ[ℂ] Module.End ℂ X}
    (h : Compatible D t d) (h' : Compatible D t e) : d = e := by
  apply AlgHom.ext
  intro a
  have ha : a ∈ Algebra.adjoin ℂ D.generators := by rw [D.span]; trivial
  refine Algebra.adjoin_induction (motive := fun a _ ↦ d a = e a) ?_ ?_ ?_ ?_ ha
  · intro r hr
    ext x
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      fun L ↦ (h ⟨r,hr⟩ x L).unique (h' ⟨r,hr⟩ x L)
  · intro c
    rw [AlgHom.commutes,AlgHom.commutes]
  · intro a b _ _ ha hb
    rw [map_add,map_add,ha,hb]
  · intro a b _ _ ha hb
    rw [map_mul,map_mul,ha,hb]

end InductionStep

end BMSZ.Analysis.SectionTen
