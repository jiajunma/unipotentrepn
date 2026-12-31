import CombUnipotent.LeviExtension.CompactPencilLift
import CombUnipotent.LeviExtension.MarkedPencilPoint
import CombUnipotent.LeviExtension.MarkedPencilTime
import CombUnipotent.LeviExtension.MarkedPencilNontrivial
import CombUnipotent.LeviExtension.SignedPencilAbsolute

/-! # Obtain the Cartan geometric identity for a corrected path from its centered readings and punctured complex realization -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {α : Type} [Finite α] {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Obtain the Cartan geometric identity for a corrected path from its centered readings and punctured complex realization. -/
theorem marked_pencil_lift (hE : Isotropic Q E) (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (v : End ℂ (middle Q E)) (a : End ℂ V) (T : End ℂ V)
    (e : Y ≃ₗ[ℂ] (Option α → ℂ)) (F : Y → End ℂ V)
    (q : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)
    (hq : q (MvPowerSeries.X none) = MvPowerSeries.X ())
    (D : MvPowerSeries Unit ℂ ⊗[ℂ] ↥Q.g)
    (hD : ∀ l : Dual ℂ (End ℂ V), rational_value e (fun i ↦ q (MvPowerSeries.X i))
      (fun y ↦ l (F y - T))
      (read l (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) D)))
    (hloc : near_zero e (fun y ↦ e y none ≠ 0 →
      ∃ (g : G) (h : H),
        F y = (s.rep g).conj (e y none • a + (s.rep h.val).conj (middleLift hE v)))) :
    let u := ((IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp
      (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))))
    let c := algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω (transverse_series α (MvPowerSeries.X none))
    ∃ (χ : CoverRing.ring s →ₐ[ℂ] Ω) (ξ : leviRing s H →ₐ[ℂ] Ω),
      u.toLinearMap.rTensor (End ℂ V)
        (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) D) + (1 : Ω) ⊗ₜ[ℂ] T = geometricConjugation s χ
        (c • ((1 : Ω) ⊗ₜ[ℂ] a) + (middleLift hE).lTensor Ω
          (regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
            (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] v))) := by
  dsimp only
  let u := ((IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp
    (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))))
  let X := u.toLinearMap.rTensor (End ℂ V)
    (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) D) + (1 : Ω) ⊗ₜ[ℂ] T
  let x := fun i ↦ u (q (MvPowerSeries.X i))
  have hAbs := signed_pencil_absolute e (fun i ↦ q (MvPowerSeries.X i)) F T
    (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) D) u hD
  obtain ⟨χ, ξ, hχ⟩ := compact_pencil_lift hE hl r hr v a e F x X
    (marked_pencil_point (Ω := Ω) q) none
    (marked_pencil_nontrivial (Ω := Ω) q hq) hAbs hloc
  have hxtime : x none = algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
      (transverse_series α (MvPowerSeries.X none)) := by
    dsimp only [x, u]
    exact marked_pencil_time (Ω := Ω) q hq
  rw [hxtime] at hχ
  exact ⟨χ, ξ, hχ⟩

end BMSZ.Theory.LeviExtension.CompactBase
