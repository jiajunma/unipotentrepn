import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Lifting invariant vectors in finite inner product spaces -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped TensorProduct InnerProductSpace

theorem adjoint_pair_sum {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (A B : Module.End ℂ V)
    (C D : Module.End ℂ W) (h : ∀ v w, inner ℂ (A v) w = inner ℂ v (B w))
    (k : ∀ v w, inner ℂ (C v) w = inner ℂ v (D w)) (x y : WithLp 2 (V × W)) :
    inner ℂ (LinearMap.withLpMap 2 (A.prodMap C) x) y = inner ℂ x (LinearMap.withLpMap 2 (B.prodMap D) y) := by
  change inner ℂ (A x.ofLp.1) y.ofLp.1 + inner ℂ (C x.ofLp.2) y.ofLp.2 =
    inner ℂ x.ofLp.1 (B y.ofLp.1) + inner ℂ x.ofLp.2 (D y.ofLp.2)
  rw [h, k]

theorem orthogonal_lift {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (K : Submodule ℂ V) (v : V) :
    ∃ w ∈ Kᗮ, v - w ∈ K := by
  obtain ⟨y, hy, z, hz, h⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) v
  refine ⟨z, hz, ?_⟩
  rw [h, add_sub_cancel_right]
  exact hy

theorem orthogonal_fixed {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (K : Submodule ℂ V) (A B : Module.End ℂ V) (h : ∀ v w, inner ℂ (A v) w = inner ℂ v (B w))
    (hb : ∀ x ∈ K, B x ∈ K) (v : V) (hv : v ∈ Kᗮ) (ha : A v ∈ K) :
    A v = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [h]
  exact (K.mem_orthogonal' v).mp hv _ (hb _ ha)

end BMSZ.Theory.Paper.JAMS.AdjointSpace
