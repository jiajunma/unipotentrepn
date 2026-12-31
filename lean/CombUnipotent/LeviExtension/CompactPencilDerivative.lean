import CombUnipotent.LeviExtension.CompactPencilPath
import CombUnipotent.LeviExtension.PencilTangentPath

/-! # Attach a commutator formula for the derivative to the geometric pencil lift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {α : Type} [Finite α] {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Attach a commutator formula for the derivative to the geometric pencil lift. -/
theorem compact_pencil_derivative (hE : Isotropic Q E) (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (v : End ℂ (middle Q E)) (a : End ℂ V) (T : End ℂ V)
    (ht : T ∈ Q.p)
    (w : ↥(orbit_directions Q T ⊓ Q.p) ≃ₗ[ℂ] (α → ℂ))
    (e : (↥(orbit_directions Q T ⊓ Q.p) × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (p : Q.g × ℂ →ₗ[ℂ] ↥(orbit_directions Q T ⊓ Q.p))
    (he : ∀ y : ↥(orbit_directions Q T ⊓ Q.p) × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1))
    (hp : ∀ x : ↥(orbit_directions Q T ⊓ Q.p), p (⟨x.val,x.prop.2.1⟩,0) = x)
    (z : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (hz : ∀ f, (z f).fst = origin Unit ℂ f) (h1 : (z (MvPowerSeries.X ())).snd = 1)
    (A : End ℂ V) (hA : A ∈ Q.p)
    (R : ↥(orbit_directions Q T ⊓ Q.p) × ℂ → End ℂ V) (hR : regular_vector e R)
    (hRmem : near_zero e (fun y ↦ R y ∈ Q.p))
    (hloc : near_zero e (fun y ↦ e y none ≠ 0 →
      ∃ (g : G) (h : H), T + (e y none) • A + (e y none)^2 • R y =
        (s.rep g).conj (e y none • a + (s.rep h.val).conj (middleLift hE v)))) :
    let u := ((IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp
      (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))))
    let c := algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω (transverse_series α (MvPowerSeries.X none))
    ∃ (D : MvPowerSeries Unit ℂ ⊗[ℂ] ↥Q.g)
      (χ : CoverRing.ring s →ₐ[ℂ] Ω) (ξ : leviRing s H →ₐ[ℂ] Ω),
      (∃ X : End ℂ V, ∀ l : Dual ℂ (End ℂ V),
        (z (read l (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) D))).snd = l (⁅X,T⁆ + A)) ∧
      (origin Unit ℂ).toLinearMap.rTensor ↥Q.g D = 0 ∧
      (∀ i, read ((LinearMap.proj i).comp w.toLinearMap)
        ((p.comp (LinearMap.inl ℂ ↥Q.g ℂ)).lTensor (MvPowerSeries Unit ℂ) D) = 0) ∧
        u.toLinearMap.rTensor (End ℂ V)
          (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) D) + (1 : Ω) ⊗ₜ[ℂ] T = geometricConjugation s χ
          (c • ((1 : Ω) ⊗ₜ[ℂ] a) + (middleLift hE).lTensor Ω
            (regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
              (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] v))) := by
  obtain ⟨d, q, D, hd, htime, hq, h0, hD0, htrans, hD, χ, ξ, hgeom⟩ :=
    compact_pencil_path (Ω := Ω) hE hl r hr v a T ht w e p he hp A hA R hR hRmem hloc
  obtain ⟨x, hx⟩ := pencil_tangent_path e d T A R z q
    (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) D) hz h1 hq h0 hR hD
  refine ⟨D, χ, ξ, ?_, hD0, htrans, hgeom⟩
  exact ⟨d x, hx⟩

end BMSZ.Theory.LeviExtension.CompactBase
