import CombUnipotent.Theory.JAMSFullModel

/-! # Scalars and sums in the finite conjugation models -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped TensorProduct InnerProductSpace

theorem represented_scalar {f : Family} {n : ℕ} (s : f.fullGroup n → f.fullGroup n) (c : ℂ) :
    represented s (algebraMap ℂ (f.U n) c) := by
  let P : FullModel f n s :=
    { V := ℂ
      norm := inferInstance
      ip := inferInstance
      fin := inferInstance
      d := fun _ => LinearMap.id
      q := Algebra.linearMap ℂ (f.U n)
      adj := by
        intro g v w
        rfl
      equiv := by
        intro g v
        exact ((f.fullAction n g).commutes v).symm }
  refine ⟨P, c, ?_⟩
  rfl

theorem represented_add {f : Family} {n : ℕ} {s : f.fullGroup n → f.fullGroup n} {u v : f.U n} (hu
    : represented s u) (hv : represented s v) :
    represented s (u + v) := by
  rcases hu with ⟨P, x, rfl⟩
  rcases hv with ⟨Q, y, rfl⟩
  refine ⟨{ V := WithLp 2 (P.V × Q.V),
             norm := inferInstance,
             ip := inferInstance,
             fin := inferInstance,
             d := fun g ↦ LinearMap.withLpMap 2 ((P.d g).prodMap (Q.d g)),
             q := (P.q.coprod Q.q).comp (WithLp.linearEquiv 2 ℂ (P.V × Q.V)).toLinearMap,
             adj := fun g ↦ adjoint_pair_sum _ _ _ _ (P.adj g) (Q.adj g),
             equiv := ?_ },
            WithLp.toLp 2 (x, y), ?_⟩
  · intro g z
    change P.q (P.d g z.ofLp.1) + Q.q (Q.d g z.ofLp.2) =
      f.fullAction n g (P.q z.ofLp.1 + Q.q z.ofLp.2)
    rw [P.equiv, Q.equiv, map_add]
  · rfl

end BMSZ.Theory.Paper.JAMS.Family
