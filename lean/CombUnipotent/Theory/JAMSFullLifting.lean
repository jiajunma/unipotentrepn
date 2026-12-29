import CombUnipotent.Theory.JAMSFullTensor
import CombUnipotent.Theory.JAMSFullSums

/-! # Multiplication and invariant lifts modulo a stable subspace -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped TensorProduct InnerProductSpace

theorem represented_mul {f : Family} {n : ℕ} {s : f.fullGroup n → f.fullGroup n} {u v : f.U n} (hu
    : represented s u) (hv : represented s v) :
    represented s (u * v) := by
  rcases hu with ⟨P, x, rfl⟩
  rcases hv with ⟨Q, y, rfl⟩
  refine ⟨{
    V := P.V ⊗[ℂ] Q.V
    d := fun g => TensorProduct.map (P.d g) (Q.d g)
    q := (LinearMap.mul' ℂ (f.U n)).comp (TensorProduct.map P.q Q.q)
    adj := fun g =>
      full_tensor_adjoint (P.d g) (P.d (s g)) (Q.d g) (Q.d (s g)) (P.adj g) (Q.adj g)
    equiv := fun g =>
      full_tensor_equivariant P.q Q.q (P.d g) (Q.d g) (f.fullAction n g)
        (P.equiv g) (Q.equiv g)
        ((LinearMap.mul' ℂ (f.U n)).comp (TensorProduct.map P.q Q.q))
        (fun _ _ => rfl)
  }, x ⊗ₜ[ℂ] y, ?_⟩
  rfl

theorem represented_lift {f : Family} {n : ℕ} {s : f.fullGroup n → f.fullGroup n} (K : Submodule ℂ
    (f.U n)) (hK : ∀ g : f.fullGroup n, ∀ u ∈ K, f.fullAction n g u ∈ K) {u : f.U n} (hu :
    represented s u) (h : ∀ g : f.fullGroup n, f.fullAction n g u - u ∈ K) :
    ∃ z ∈ f.invariants n, u - z ∈ K := by
  rcases hu with ⟨P, v, rfl⟩
  let H : Submodule ℂ P.V := K.comap P.q
  obtain ⟨w, hw, hvw⟩ := AdjointSpace.orthogonal_lift H v
  have hpres : ∀ (t : f.fullGroup n) (x : P.V), x ∈ H → P.d t x ∈ H := by
    intro t x hx
    change P.q x ∈ K at hx
    change P.q (P.d t x) ∈ K
    rw [P.equiv]
    exact hK t (P.q x) hx
  have hfixed : ∀ g : f.fullGroup n, P.d g w = w := by
    intro g
    have h1 : P.d g v - v ∈ H := by
      change P.q (P.d g v - v) ∈ K
      rw [map_sub, P.equiv]
      exact h g
    have h2 : P.d g (v - w) ∈ H := hpres g (v - w) hvw
    have hcomb : (P.d g v - v) - P.d g (v - w) + (v - w) ∈ H :=
      H.add_mem (H.sub_mem h1 h2) hvw
    have hdiffw : P.d g w - w ∈ H := by
      have heq : P.d g w - w =
          (P.d g v - v) - P.d g (v - w) + (v - w) := by
        rw [map_sub]
        abel
      rw [heq]
      exact hcomb
    exact fixed_modulo_orthogonal H (P.d g) (P.d (s g)) (P.adj g)
      (fun x hx => hpres (s g) x hx) w hw hdiffw
  refine ⟨P.q w, ?_, ?_⟩
  · change ∀ g : f.fullGroup n, f.fullAction n g (P.q w) = P.q w
    intro g
    rw [← P.equiv, hfixed g]
  · change P.q (v - w) ∈ K at hvw
    rw [map_sub] at hvw
    exact hvw

end BMSZ.Theory.Paper.JAMS.Family
