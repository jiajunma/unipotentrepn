import CombUnipotent.LeviExtension.CompactPencilPoint
import CombUnipotent.LeviExtension.LeviMiddleRegular
import CombUnipotent.LeviExtension.GeometricConjugationRead
import CombUnipotent.Orbit.Eigenflag.PrincipalOpen

/-! # The near-zero factorizations agree after the pointwise middle-lift rewrite -/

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

/-- The near-zero factorizations agree after the pointwise middle-lift rewrite. -/
theorem compact_pencil_open
    (hE : Isotropic Q E)
    (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (v : End ℂ (middle Q E))
    (a : End ℂ V)
    (e : Y ≃ₗ[ℂ] (σ → ℂ))
    (F : Y → End ℂ V)
    (t : σ)
    (hF : near_zero e (fun y ↦ e y t ≠ 0 → ∃ (g : G) (h : H),
      F y = (s.rep g).conj (e y t • a + (s.rep h.val).conj (middleLift hE v)))) :
    near_zero e (fun y ↦ e y t ≠ 0 → ∃ (g : G) (h : H),
      F y = (s.rep g).conj (e y t • a + middleLift hE ((r h).conj v))) := by
  apply hF.mono
  intro y hy hne
  obtain ⟨g, h, hgy⟩ := hy hne
  refine ⟨g, h, ?_⟩
  have hW : (s.rep h.val).conj (middleLift hE v) =
      middleLift hE ((r h).conj v) :=
    witt_middle_conjugate hE (s.rep h.val) (s.compact _) (hl h.property) (r h) (hr h) v
  rw [hW] at hgy
  exact hgy

end BMSZ.Theory.LeviExtension.CompactBase
