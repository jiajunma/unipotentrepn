import CombUnipotent.Theory.GoodIntegralVectorSeminorm
import CombUnipotent.Theory.GoodIntegralVectorClosed

/-! # A common compact parameter space for all derivative seminorms -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical Uniformity

namespace Directional.VectorGraph



theorem submodule_pi {W J I : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] {p : SeminormFamily ℂ W I} (hp : WithSeminorms p)
    (S : Submodule ℂ (J → W)) :
    WithSeminorms (fun i : J × I ↦
      (p i.2).comp ((LinearMap.proj i.1).comp S.subtype)) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hp ⊢
  rw [nhds_induced (Subtype.val : S → J → W),nhds_pi,Filter.pi,iInf_prod]
  simp only [comap_iInf,comap_comap,show (0 : S).val = 0 from rfl,Pi.zero_apply,hp]
  rfl

/-- The countable compact exhaustion is represented by maps out of one
fixed compact space, as required by the compact-open scalar probes. -/
structure Exhaustion (H : Type) [TopologicalSpace H] where
  X : Type
  [topology : TopologicalSpace X]
  [compact : CompactSpace X]
  sample : ℕ → X → H
  continuous : ∀ n, Continuous (sample n)
  cover : ∀ s : Set H, IsCompact s → ∃ n, s ⊆ Set.range (sample n)

attribute [instance] Exhaustion.topology Exhaustion.compact

variable {H : Type} [TopologicalSpace H]

theorem exhaustion [One H] [WeaklyLocallyCompactSpace H] [SigmaCompactSpace H] :
    Nonempty (Exhaustion H) := by
  let k := CompactExhaustion.choice H
  let S (n : ℕ) := insert (1 : H) (k n)
  let X := ∀ n, ↥(S n)
  have hs (n) : IsCompact (S n) := (k.isCompact n).insert _
  let : ∀ n, CompactSpace (S n) := fun n ↦ isCompact_iff_compactSpace.mp (hs n)
  let a (n) (z : X) := (z n).val
  have hc (n) : Continuous (a n) := continuous_subtypeVal.comp (continuous_apply n)
  have he (s : Set H) (hs : IsCompact s) : ∃ n, s ⊆ Set.range (a n) := by
    obtain ⟨n,hn⟩ := k.exists_superset_of_isCompact hs
    refine ⟨n,fun y hy ↦ ?_⟩
    let b (i : ℕ) : S i := ⟨1,Set.mem_insert _ _⟩
    let t : S n := ⟨y,Set.mem_insert_of_mem _ (hn hy)⟩
    exact ⟨Function.update b n t,congrArg Subtype.val (Function.update_self n t b)⟩
  exact ⟨{ X := X, sample := a, continuous := hc, cover := he }⟩

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
