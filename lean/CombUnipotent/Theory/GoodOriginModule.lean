import CombUnipotent.Theory.GoodOriginFiltration

/-! # The polynomial module supported at the zero matrix -/

noncomputable section

namespace BMSZ.Theory.GoodOrigin
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD

variable (S : ClassicalGroup) (X : Type) [AddCommGroup X] [Module ℂ X]

/-- The complexified compact acts through the chosen square root.
It is cancelled by the inverse vacuum in the common cover. -/
def lifted (g : GroupOf S) : (layers S.V X).Gr →+ (layers S.V X).Gr :=
  (SquareRoot.root S.space S.sig.kind g •
    (LinearMap.id : Module.End ℂ (layers S.V X).Gr)).toAddMonoidHom

theorem lift_scalar (g : GroupOf S) (z : (layers S.V X).Gr) :
    lifted S X g z = SquareRoot.root S.space S.sig.kind g • z := rfl

theorem compatible : Polarized.Compatible (shared S) (lifted S X) where
  one m := by rw [lift_scalar,map_one,one_smul]
  mul g h m := by rw [lift_scalar,lift_scalar,lift_scalar,map_mul,mul_smul]
  linear g c m := by rw [lift_scalar,lift_scalar,smul_comm]
  semi g p m := by
    rw [scalar,scalar,lift_scalar,lift_scalar,Moment.ev,MvPolynomial.eval_rename,smul_comm]
    have e : (fun a : Coordinate S.V ↦ a 0) ∘
        conjugate ((shared S).rep g⁻¹) = fun a : Coordinate S.V ↦ a 0 := by
      funext a
      simp
    rw [e]

theorem algebraic : (compatible S X).Algebraic := by
  intro m
  refine ⟨_,Regular.Expression.pure 1 m,fun g ↦ ?_⟩
  change _ = SquareRoot.root S.space S.sig.kind g⁻¹ • lifted S X g m
  rw [lift_scalar,← mul_smul,← map_mul,inv_mul_cancel,map_one,map_one]

theorem noetherian [FiniteDimensional ℂ X] :
    IsNoetherian (Poly S.V) (layers S.V X).Gr := by
  have := tower S.V X
  have := Module.Finite.of_surjective (identification S.V X).symm.toLinearMap
    (identification S.V X).symm.surjective
  exact isNoetherian_of_tower ℂ inferInstance

theorem annihilation {xs : DualPart} (hx : Below (0 : Module.End ℂ S.V) xs) :
    power (layers S.V X).Gr (output S.space xs) 1 = ⊥ := by
  rw [Cycle.power_iff,pow_one]
  intro p hp
  apply Module.mem_annihilator.mpr
  intro z
  rw [scalar,hp 0 S.space.p.zero_mem hx,zero_smul]

end BMSZ.Theory.GoodOrigin
