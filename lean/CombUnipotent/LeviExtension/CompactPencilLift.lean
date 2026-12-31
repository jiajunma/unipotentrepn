import CombUnipotent.LeviExtension.OperatorPencilLift
import CombUnipotent.LeviExtension.CompactPencilOpen
import CombUnipotent.LeviExtension.CompactPencilFinite
import CombUnipotent.LeviExtension.LeviMiddleRegular
import CombUnipotent.LeviExtension.GeometricConjugationRead

/-! # Lift an actual cover and Levi pencil to two characters at the prescribed parameter point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {Y σ : Type} [AddCommGroup Y] [Module ℂ Y]
    [Finite σ] {Ω : Type} [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Lift an actual cover and Levi pencil to two characters at the prescribed parameter point. -/
theorem compact_pencil_lift (hE : Isotropic Q E) (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (v : End ℂ (middle Q E)) (a : End ℂ V)
    (e : Y ≃ₗ[ℂ] (σ → ℂ)) (F : Y → End ℂ V)
    (x : σ → Ω) (X : Ω ⊗[ℂ] End ℂ V)
    (hx : local_point x) (t : σ) (ht : x t ≠ 0)
    (hF : ∀ l : Dual ℂ (End ℂ V), rational_value e x (fun y ↦ l (F y)) (read l X))
    (hloc : near_zero e (fun y ↦ e y t ≠ 0 →
      ∃ (g : G) (h : H),
        F y = (s.rep g).conj (e y t • a + (s.rep h.val).conj (middleLift hE v)))) :
    ∃ (χ : CoverRing.ring s →ₐ[ℂ] Ω) (ξ : leviRing s H →ₐ[ℂ] Ω),
      X = geometricConjugation s χ
        (x t • ((1 : Ω) ⊗ₜ[ℂ] a) + (middleLift hE).lTensor Ω
          (regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
            (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] v))) := by
  letI : Algebra.FiniteType ℂ (CoverRing.ring s) := CoverRing.finite s
  letI : Algebra.FiniteType ℂ (leviRing s H) := compact_pencil_finite
  obtain ⟨χ, ξ, h⟩ := operator_pencil_lift
    (A := CoverRing.ring s) (C := leviRing s H)
    (T := fun g : G ↦ (s.rep g).conj.toLinearMap)
    (S := fun h : H ↦ (r h).conj.toLinearMap)
    (j := middleLift hE) (a := a) (v := v) (e := e) (x := x)
    (X := X) (F := F)
    (geometric_conjugation_regular s)
    (levi_middle_regular hE hl r hr v)
    hx t ht hF (compact_pencil_open hE hl r hr v a e F t hloc)
  exact ⟨χ, ξ, h⟩

end BMSZ.Theory.LeviExtension.CompactBase
