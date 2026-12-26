import CombUnipotent.Fock.Differentiate

/-! # No continuous invariant pairing for the two positive tensor actions -/

noncomputable section

namespace BMSZ.UnitaryFock
open Module LinearMap Finset

open BMSZ.Theory Filter Topology

variable {G H K : Type} [Group G] [Group H] [Group K]
  {X : Action (G × H)} {Y : Action (H × K)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [T2Space V]

/-- Polynomial Fock model data only. Membership of the three pairs of
operators in the derived action is the oscillator formula. No assumption
of vanishing or information on the theta lifts enters here. -/
structure Model (X : Action (G × H)) (Y : Action (H × K)) where
  η : Outer →ₗ[ℂ] X.V
  ζ : Inner →ₗ[ℂ] Y.V
  outer_dense : DenseRange η
  inner_dense : DenseRange ζ
  a : ℂ
  b : ℂ
  creation : b ≠ 0
  first : (torus Prod.fst,torus Prod.fst) ∈ derived X Y η ζ
  second : (torus Prod.snd,torus Prod.snd) ∈ derived X Y η ζ
  lowering : (root a b,root a b) ∈ derived X Y η ζ

theorem Model.vanish (D : Model X Y) {f : X.V →ₗ[ℂ] Y.V →ₗ[ℂ] V}
    (hc : Continuous fun p : X.V × Y.V ↦ f p.1 p.2)
    (hf : Invariant X Y f) (x y) : f x y = 0 := by
  have he := consecutive_zero D.creation
    (diagonal_of_mem hc hf D.first) (diagonal_of_mem hc hf D.second)
    (diagonal_of_mem hc hf D.lowering)
  have eqn : (fun p : X.V × Y.V ↦ f p.1 p.2) = fun _ ↦ (0 : V) := by
    apply (D.outer_dense.prodMap D.inner_dense).equalizer hc continuous_const
    funext ⟨p,q⟩
    exact DFunLike.congr_fun (DFunLike.congr_fun he p) q
  exact congrFun eqn (x,y)

end BMSZ.UnitaryFock
