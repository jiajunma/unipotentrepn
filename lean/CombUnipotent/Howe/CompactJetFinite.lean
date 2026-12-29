import CombUnipotent.Howe.SobolevTopology
import CombUnipotent.Theory.GoodSobolevOpen

/-!
# Finite-dimensional invariant subspaces for compact approximation

A finite set of compact finite vectors is contained in a common
finite-dimensional invariant subspace. This also covers the empty set.
-/

noncomputable section
namespace BMSZ.Howe.CompactJet
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.StarExact.Decay Theory.GoodSobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate

variable {G K E : Type} [Group G] [Group K] [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] (i : K →* G) (π : G →* (E →L[ℂ] E))

def Stable (W : Submodule ℂ E) : Prop := ∀ k x, x ∈ W → π (i k) x ∈ W

theorem orbit_stable (x : E) :
    Stable i π (Submodule.span ℂ (Set.range fun k ↦ π (i k) x)) := by
  let W := Submodule.span ℂ (Set.range fun k ↦ π (i k) x)
  intro k
  change W ≤ W.comap (π (i k)).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  apply Submodule.subset_span
  refine ⟨k*l,?_⟩
  simp only [map_mul]
  rfl

theorem stable_sup {V W : Submodule ℂ E} (h : Stable i π V) (g : Stable i π W) :
    Stable i π (V ⊔ W) := by
  intro k x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,h k _ ha,_,g k _ hb,(map_add _ _ _).symm⟩

theorem stable_finite [IsTopologicalAddGroup E] (s : Finset (finiteSpace i π)) :
    ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧ Stable i π W ∧ ∀ x ∈ s, x.val ∈ W := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥,inferInstance,?_,by simp⟩
    intro k x hx
    simp only [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  | @insert x s _ ih =>
    obtain ⟨W,hW,hw,he⟩ := ih
    let V := Submodule.span ℂ (Set.range fun k ↦ π (i k) x.val)
    have : FiniteDimensional ℂ V := x.property
    refine ⟨V ⊔ W,inferInstance,stable_sup i π (orbit_stable i π x.val) hw,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · apply (show V ≤ V ⊔ W from le_sup_left)
      apply Submodule.subset_span
      exact ⟨1,by simp⟩
    exact (show W ≤ V ⊔ W from le_sup_right) (he y h)

end BMSZ.Howe.CompactJet
