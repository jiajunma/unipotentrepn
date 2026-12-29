import CombUnipotent.Howe.MinimalImage
import CombUnipotent.Howe.Coefficient
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# A rank one operator from one finite rank operator

On a topologically simple representation, the scalar compression
identity forces the image of a minimum rank operator into a single
line. The defining functional of this line operator is continuous.
-/

noncomputable section
namespace BMSZ.Howe

variable {G E : Type} [Group G] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
  (π : G →* (E →L[ℂ] E))
  (s : ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
    (∀ g x, x ∈ W → π g x ∈ W) → W = ⊥ ∨ W = ⊤)

include s in
theorem simple_orbit {x : E} (hx : x ≠ 0) :
    (orbit π x).topologicalClosure = ⊤ := by
  let D := orbit π x
  have hi (g : G) : D.topologicalClosure ≤ D.topologicalClosure.comap (π g).toLinearMap := by
    apply D.topologicalClosure_minimal _ (D.isClosed_topologicalClosure.preimage (π g).continuous)
    intro v hv
    exact D.le_topologicalClosure (orbit_stable π x g hv)
  rcases s _ D.isClosed_topologicalClosure (fun g _ hv ↦ hi g hv) with ht | ht
  · exact (hx (show x ∈ (⊥ : Submodule ℂ E) from
      ht ▸ D.le_topologicalClosure (self_mem_orbit π x))).elim
  exact ht

include s in
theorem rank_one_image [SeparatingDual ℂ E] (M : Set (E →L[ℂ] E))
    (h : ∃ T ∈ M, (∃ x, T x ≠ 0) ∧ FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
    (hm : ∀ T ∈ M, ∀ (g : G) (c : ℂ), T.comp ((π g).comp T) - c • T ∈ M) :
    ∃ T ∈ M, ∃ (L : E →L[ℂ] ℂ) (x y : E), x ≠ 0 ∧ L y = 1 ∧ ∀ v, T v = L v • x := by
  obtain ⟨T,ht,⟨y,hy⟩,hf,hmin⟩ := minimum_image M h
  obtain ⟨D,hd⟩ := SeparatingDual.exists_eq_one (R := ℂ) hy
  let L : E →L[ℂ] ℂ := D.comp T
  refine ⟨T,ht,L,T y,y,hy,hd,?_⟩
  let B := T - L.smulRight (T y)
  have hz : orbit π (T y) ≤ B.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨c,hc⟩ := compressed_scalar M T ⟨y,hy⟩ hf hmin (π g) (hm T ht g)
    change T (π g (T y)) - D (T (π g (T y))) • T y = 0
    rw [hc,map_smul,hd,smul_eq_mul,mul_one,sub_self]
  have hh := (orbit π (T y)).topologicalClosure_minimal hz B.isClosed_ker
  rw [simple_orbit π s hy] at hh
  exact fun v ↦ sub_eq_zero.mp (hh (show v ∈ (⊤ : Submodule ℂ E) from Submodule.mem_top))

end BMSZ.Howe
