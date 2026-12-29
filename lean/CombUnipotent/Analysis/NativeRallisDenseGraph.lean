import CombUnipotent.Analysis.NativeRallisNonzero
import CombUnipotent.Theory.GoodIntegralOscillatorRelations

/-!
# A common dense domain for two simple topological representations
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Ordinary.Hecke
open Analysis.QuotientDual Analysis.SectionTen.InductionStep
open InducedUnitary (operators)
open scoped Classical

variable {G : Type} [Group G] {A B : Theory.Action G}
    {N : Submodule ℂ (A.V × B.V)}

/-- The two projections separate points, with no assertion about their range. -/
structure CommonGraph (A B : Theory.Action G) (N : Submodule ℂ (A.V × B.V)) : Prop where
  closed : IsClosed (N : Set (A.V × B.V))
  stable : Relation.Stable (operators A) (operators B) N
  fst : ∀ x, (x,0) ∈ N → x = 0
  snd : ∀ y, (0,y) ∈ N → y = 0
  nonzero : ∃ x y, (x,y) ∈ N ∧ x ≠ 0

namespace CommonGraph

theorem dense_of_simple (s : A.Simple) (M : Submodule ℂ A.V)
    (h : ∀ g x, x ∈ M → A.act g x ∈ M) {v : A.V} (hv : v ∈ M) (hn : v ≠ 0) :
    Dense (M : Set A.V) := by
  have he : M.topologicalClosure = ⊤ := by
    apply (s.2 _ M.isClosed_topologicalClosure ?_).resolve_left
    · intro e
      exact hn ((Submodule.mem_bot ℂ).mp (e ▸ M.le_topologicalClosure hv))
    intro g x hx
    exact (A.cont g).closure_preimage_subset _ (closure_mono (fun y hy ↦ h g y hy) hx)
  intro x
  exact show x ∈ M.topologicalClosure from he.symm ▸ Submodule.mem_top

variable (p : CommonGraph A B N)
include p

theorem left_dense (s : A.Simple) : Dense (Prod.fst '' (N : Set (A.V × B.V))) := by
  obtain ⟨x,y,h,hx⟩ := p.nonzero
  refine dense_of_simple s (N.map (LinearMap.fst ℂ A.V B.V)) ?_ ⟨(x,y),h,rfl⟩ hx
  rintro g _ ⟨⟨u,v⟩,hu,rfl⟩
  exact ⟨_,p.stable g u v hu,rfl⟩

theorem right_dense (s : B.Simple) : Dense (Prod.snd '' (N : Set (A.V × B.V))) := by
  obtain ⟨x,y,h,hx⟩ := p.nonzero
  have hy : y ≠ 0 := by rintro rfl; exact hx (p.fst _ h)
  refine dense_of_simple s (N.map (LinearMap.snd ℂ A.V B.V)) ?_ ⟨(x,y),h,rfl⟩ hy
  rintro g _ ⟨⟨u,v⟩,hu,rfl⟩
  exact ⟨_,p.stable g u v hu,rfl⟩

end CommonGraph
end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.Ordinary.Hecke
