import CombUnipotent.LeviExtension.CompactPencilDerivative
import CombUnipotent.LeviExtension.PencilTangentTime
import CombUnipotent.LeviExtension.PencilSeparationInjective

/-! # Construct distinct corrected formal displacements and their character pairs for an entire family of signed pencils -/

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
/-- Construct distinct corrected formal displacements and their character pairs for an entire family of signed pencils. -/
theorem compact_pencil_family (hE : Isotropic Q E) (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    {Λ : Type} (v : Λ → End ℂ (middle Q E)) (a : End ℂ V) (T : End ℂ V)
    (ht : T ∈ Q.p)
    (w : ↥(orbit_directions Q T ⊓ Q.p) ≃ₗ[ℂ] (α → ℂ))
    (e : (↥(orbit_directions Q T ⊓ Q.p) × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (p : Q.g × ℂ →ₗ[ℂ] ↥(orbit_directions Q T ⊓ Q.p))
    (he : ∀ y : ↥(orbit_directions Q T ⊓ Q.p) × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1))
    (hp : ∀ x : ↥(orbit_directions Q T ⊓ Q.p), p (⟨x.val,x.prop.2.1⟩,0) = x)
    (A : Λ → End ℂ V) (hA : ∀ i, A i ∈ Q.p)
    (R : Λ → ↥(orbit_directions Q T ⊓ Q.p) × ℂ → End ℂ V)
    (hR : ∀ i, regular_vector e (R i)) (hRmem : ∀ i, near_zero e (fun y ↦ R i y ∈ Q.p))
    (hloc : ∀ i, near_zero e (fun y ↦ e y none ≠ 0 →
      ∃ (g : G) (h : H), T + (e y none) • A i + (e y none)^2 • R i y =
        (s.rep g).conj (e y none • a + (s.rep h.val).conj (middleLift hE (v i)))))
    (hne : ∀ i j, i ≠ j → ∀ Z : End ℂ V, A i - A j ≠ ⁅Z,T⁆) :
    let u := ((IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp
      (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))))
    let c := algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω (transverse_series α (MvPowerSeries.X none))
    ∃ (D : Λ → MvPowerSeries Unit ℂ ⊗[ℂ] ↥Q.g)
      (χ : Λ → CoverRing.ring s →ₐ[ℂ] Ω) (ξ : Λ → leviRing s H →ₐ[ℂ] Ω),
      Function.Injective D ∧
      (∀ i, (origin Unit ℂ).toLinearMap.rTensor ↥Q.g (D i) = 0) ∧
      (∀ i j, read ((LinearMap.proj j).comp w.toLinearMap)
        ((p.comp (LinearMap.inl ℂ ↥Q.g ℂ)).lTensor (MvPowerSeries Unit ℂ) (D i)) = 0) ∧
      ∀ i, u.toLinearMap.rTensor (End ℂ V)
          (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) (D i)) + (1 : Ω) ⊗ₜ[ℂ] T =
        geometricConjugation s (χ i) (c • ((1 : Ω) ⊗ₜ[ℂ] a) + (middleLift hE).lTensor Ω
            (regularOperator (regularPointMap (ξ i) (End ℂ (middle Q E)))
              (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] (v i)))) := by
  obtain ⟨z, hz, h1⟩ := pencil_tangent_time
  choose D χ ξ hD using fun i ↦
    compact_pencil_derivative (Ω := Ω) hE hl r hr (v i) a T ht w e p he hp z hz h1
      (A i) (hA i) (R i) (hR i) (hRmem i) (hloc i)
  have ht' : ∀ i, ∃ X : End ℂ V, ∀ l : Dual ℂ (End ℂ V),
      (z (read l (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) (D i)))).snd =
        l (⁅X, T⁆ + A i) := fun i ↦ (hD i).1
  have hinj_comp : Function.Injective
      (fun i ↦ Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) (D i)) :=
    pencil_separation_injective T A z
      (fun i ↦ Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) (D i)) hne ht'
  have hinj : Function.Injective D := by
    intro i j hij
    apply hinj_comp
    exact congrArg (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ)) hij
  dsimp only
  refine ⟨D, χ, ξ, hinj, ?_, ?_, ?_⟩
  · intro i
    exact (hD i).2.1
  · intro i j
    exact (hD i).2.2.1 j
  · intro i
    exact (hD i).2.2.2

end BMSZ.Theory.LeviExtension.CompactBase
