import CombUnipotent.Fock.Seed

/-! # The vacuum coefficient for the restriction to U(1,0) -/

noncomputable section

namespace BMSZ.UnitaryFock
open BMSZ.Theory LinearMap

variable {G H K : Type} [Group G] [Group H] [Group K]
  {X T : Action (G × H)} {Y R : Action (H × K)}
  {P D : Action H} {S : Action K} {Z : Action G}

/-- On the polynomial space in two variables the scalar circle has opposite
weights and zero constant shift. The sign of the circle parameter is immaterial. -/
structure CircleModel (Y : Action (H × K)) where
  ι : Inner →ₗ[ℂ] Y.V
  dense : DenseRange ι
  param : K → ℂ
  act : ∀ k x u, Y.act (1,k) (ι (mon x u)) =
    ((param k)^(x ()).1 * (param k)⁻¹^(x ()).2) • ι (mon x u)
  coeff : Y.V →L[ℂ] ℂ
  constant : ∀ x u, coeff (ι (mon x u)) = if x () = (0,0) then 1 else 0

theorem CircleModel.vacuum (M : CircleModel Y) (k y) :
    M.coeff (Y.act (1,k) y) = M.coeff y := by
  suffices (fun y ↦ M.coeff (Y.act (1,k) y)) = M.coeff from congrFun this y
  apply M.dense.equalizer (M.coeff.continuous.comp (Y.cont _)) M.coeff.continuous
  suffices M.coeff.toLinearMap.comp ((Y.act (1,k)).comp M.ι) =
      M.coeff.toLinearMap.comp M.ι from congrArg DFunLike.coe this
  apply ext_mon
  intro x u
  change M.coeff (Y.act (1,k) (M.ι (mon x u))) = M.coeff (M.ι (mon x u))
  rw [M.act,map_smul,M.constant]
  by_cases h : x () = (0,0) <;> simp [h]

theorem CircleModel.cancel (M : CircleModel Y)
    {A : Action K} (E : DualPair A S) (hn : Nontrivial A.V)
    (ha : ∀ k v, A.act k v = v) : Nonempty (Cancel Y S) := by
  obtain ⟨f,hf,hi⟩ := E.fixed_functional hn ha
  refine ⟨⟨M.coeff,f,⟨M.ι (mon 0 0),?_⟩,hf,?_⟩⟩
  · rw [M.constant]
    exact one_ne_zero
  · intro k x y
    rw [M.vacuum,hi]

end BMSZ.UnitaryFock
