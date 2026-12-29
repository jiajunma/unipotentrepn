import CombUnipotent.Annihilator.Projector

/-!
# Translating annihilator inclusions

On the image of a projector p, an element r acts by the matrix Δ(r)p
on the original space. This also covers the zero image at a singular weight.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall BMSZ.Theory.Annihilator Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- The finite tensor action Δ and a lift of the block idempotent. -/
structure Translation (R : Type) [Ring R] [Algebra ℂ R] extends MatrixLift R where
  Δ : R →ₐ[ℂ] Matrix (Fin n) (Fin n) R

namespace Translation

variable (T : Translation R) (M N : Fibre R)

/-- A concrete realization of the translated module, including zero. -/
structure Output where
  idem (v) : T.act M (T.act M v) = T.act M v
  inc : N.V →ₗ[ℂ] (Fin T.n → M.V)
  inj : Function.Injective inc
  range_eq : Set.range inc = Set.range (T.act M)
  equiv (r : R) (u : N.V) (i : Fin T.n) :
    inc (N.d r u) i = ∑ j, M.d (T.Δ r i j) (inc u j)

abbrev multiplied (r : R) : MatrixLift R :=
  ⟨T.n,fun i k ↦ ∑ j, T.Δ r i j * T.entry j k⟩

theorem multiplied_act (r : R) (v : Fin T.n → M.V) (i : Fin T.n) :
    (T.multiplied r).act M v i = ∑ j, M.d (T.Δ r i j) (T.act M v j) := by
  simp only [multiplied,MatrixLift.act,map_sum,LinearMap.sum_apply,map_mul,mul_apply_eq_comp]
  exact Finset.sum_comm

namespace Output
variable {T M N} {M' N' : Fibre R} (q : T.Output M N)
include q

theorem criterion (r : R) :
    r ∈ N.ann ↔ (T.multiplied r).kills M := by
  constructor
  · intro h v
    obtain ⟨u,hu⟩ := q.range_eq.symm.subset (Set.mem_range_self v)
    funext i
    rw [T.multiplied_act,← hu,← q.equiv,mem.mp h,map_zero]
  · intro h
    apply mem.mpr
    intro u
    obtain ⟨v,hv⟩ := q.range_eq.subset (Set.mem_range_self u)
    apply q.inj
    funext i
    rw [q.equiv,← hv,← T.multiplied_act,h,map_zero]

theorem mono (q' : T.Output M' N') (h : M.ann ≤ M'.ann) : N.ann ≤ N'.ann :=
  fun r hr ↦ (q'.criterion r).mpr ((T.multiplied r).monotone h ((q.criterion r).mp hr))

theorem same (q' : T.Output M' N') (h : M.ann = M'.ann) : N.ann = N'.ann :=
  le_antisymm (q.mono q' h.le) (q'.mono q h.ge)

theorem tensor_le {U : Fibre R} (t : Fibre.Tensor T.Δ M U) : U.ann ≤ N.ann := by
  intro r hr
  apply mem.mpr
  intro u
  apply q.inj
  funext i
  rw [q.equiv,map_zero]
  exact Finset.sum_eq_zero fun j _ ↦ mem.mp ((t.entries r).mp hr i j) _

end Output
end Translation

end BMSZ.Counting.Continuation.AV
