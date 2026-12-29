import CombUnipotent.Theory.JAMSOrthogonal
import CombUnipotent.Theory.JAMSTensor
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # Finite inner product spaces for the adjoint action on a generated algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace

open scoped TensorProduct InnerProductSpace

variable {L U : Type} [Ring U] [Algebra ℂ U]

/-- A finite-dimensional space mapping to the algebra, equivariantly for
commutators by the specified generators. The map need not be injective. -/
structure Model (g : L → U) (starL : L → L) where
  V : Type
  [norm : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  [fin : FiniteDimensional ℂ V]
  d : L → Module.End ℂ V
  q : V →ₗ[ℂ] U
  adj (x : L) (v w : V) : inner ℂ (d x v) w = inner ℂ v (d (starL x) w)
  equiv (x : L) (v : V) : q (d x v) = g x * q v - q v * g x

attribute [instance] Model.norm Model.ip Model.fin

variable {g : L → U} {starL : L → L}

def scalarModel (g : L → U) (starL : L → L) : Model g starL where
  V := ℂ
  d _ := 0
  q := Algebra.linearMap ℂ U
  adj := by intros; simp
  equiv := by
    intro x v
    change algebraMap ℂ U 0 = g x * algebraMap ℂ U v - algebraMap ℂ U v * g x
    rw [map_zero, eq_comm, sub_eq_zero]
    exact (Algebra.commutes v (g x)).symm

def sumModel (P Q : Model g starL) : Model g starL where
  V := WithLp 2 (P.V × Q.V)
  d x := LinearMap.withLpMap 2 ((P.d x).prodMap (Q.d x))
  q := (P.q.coprod Q.q).comp (WithLp.linearEquiv 2 ℂ (P.V × Q.V)).toLinearMap
  adj x := adjoint_pair_sum _ _ _ _ (P.adj x) (Q.adj x)
  equiv := by
    intro x v
    change P.q (P.d x v.ofLp.1) + Q.q (Q.d x v.ofLp.2) =
      g x * (P.q v.ofLp.1 + Q.q v.ofLp.2) - (P.q v.ofLp.1 + Q.q v.ofLp.2) * g x
    rw [P.equiv, Q.equiv, mul_add, add_mul]
    abel

def tensorModel (P Q : Model g starL) : Model g starL where
  V := P.V ⊗[ℂ] Q.V
  d x := (P.d x).rTensor Q.V + (Q.d x).lTensor P.V
  q := (LinearMap.mul' ℂ U).comp (TensorProduct.map P.q Q.q)
  adj x := adjoint_pair_tensor _ _ _ _ (P.adj x) (Q.adj x)
  equiv x := product_map_commutator P.q Q.q _ _ (g x) (P.equiv x) (Q.equiv x) _
    (fun _ _ ↦ rfl)

def Realized (g : L → U) (starL : L → L) (u : U) : Prop :=
  ∃ P : Model g starL, ∃ v : P.V, P.q v = u

/-- Local finite-dimensionality follows by sums and products of realizations. -/
theorem realize_all (hgen : Algebra.adjoin ℂ (Set.range g) = ⊤)
    (h : ∀ x, Realized g starL (g x)) (u : U) : Realized g starL u := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range g) := by rw [hgen]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact h x
  | algebraMap c => exact ⟨scalarModel g starL, c, rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, v, rfl⟩ := ha
    obtain ⟨Q, w, rfl⟩ := hb
    exact ⟨sumModel P Q, WithLp.toLp 2 (v, w), rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P, v, rfl⟩ := ha
    obtain ⟨Q, w, rfl⟩ := hb
    exact ⟨tensorModel P Q, v ⊗ₜ[ℂ] w, rfl⟩

theorem central_of_fixed (P : Model g starL) (hgen : Algebra.adjoin ℂ (Set.range g) = ⊤)
    (v : P.V) (hv : ∀ x, P.d x v = 0) : P.q v ∈ Subalgebra.center ℂ U := by
  apply Subalgebra.mem_center_iff.mpr
  intro a
  have ha : a ∈ Algebra.adjoin ℂ (Set.range g) := by rw [hgen]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨x, rfl⟩ := ha
    exact sub_eq_zero.mp (by rw [← P.equiv, hv, map_zero])
  | algebraMap c => exact Algebra.commutes c _
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- A central element in the image has a fixed lift. -/
theorem fixed_lift (P : Model g starL) (v : P.V) (hv : P.q v ∈ Subalgebra.center ℂ U) :
    ∃ w : P.V, P.q w = P.q v ∧ ∀ x, P.d x w = 0 := by
  obtain ⟨w, hw, h⟩ := orthogonal_lift (LinearMap.ker P.q) v
  have he : P.q w = P.q v := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.symm
  refine ⟨w, he, fun x ↦ orthogonal_fixed _ _ _ (P.adj x) ?_ w hw ?_⟩
  · intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    rw [P.equiv, hy, mul_zero, zero_mul, sub_self]
  · rw [LinearMap.mem_ker, P.equiv, he, sub_eq_zero]
    exact Subalgebra.mem_center_iff.mp hv (g x)

end BMSZ.Theory.Paper.JAMS.AdjointSpace
