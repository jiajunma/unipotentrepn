import CombUnipotent.AC.Source
import CombUnipotent.AC.Coordinates
import CombUnipotent.Analysis.IntegralPolarMatrix
import CombUnipotent.Howe.CompactCoordinates
import CombUnipotent.LeviExtension.BaseTranslation

/-! # Matrix polynomials as finite continuous functions on the real compact preimage -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open MeasureTheory

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

theorem matrix_polynomial {f : G → ℂ} (hf : MatrixMap s f) :
    ∃ p : Poly V, ∀ g, ev (s.rep g).toLinearMap p = f g := by
  obtain ⟨P,hP,h⟩ := hf
  obtain ⟨p,hp⟩ := hP.profile (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  exact ⟨p,fun g ↦ (hp _).trans (h g)⟩

theorem polynomial_matrix (s : Cover G Q) (p : Poly V) :
    MatrixMap s (fun g ↦ ev (s.rep g).toLinearMap p) :=
  MatrixMap.polynomial (fun g ↦ Infinitesimal.point (s.rep g).toLinearMap)
    (fun i ↦ MatrixMap.coord i) p

theorem on_compact [TopologicalSpace s.realCompact] (hc : CompactCoordinates s)
    {f : G → ℂ} (hf : MatrixMap s f) : Continuous fun k : s.realCompact ↦ f k.val := by
  obtain ⟨p,hp⟩ := matrix_polynomial hf
  exact (hc.polynomial p).congr (fun k ↦ hp k.val)

variable [FiniteDimensional ℂ V]

theorem matrix_regular {f : G → ℂ} (hf : MatrixMap s f) : f ∈ CoverRing.ring s := by
  obtain ⟨p,hp⟩ := matrix_polynomial hf
  rw [show f = (CoverRing.polynomial s p).val from
    funext fun g ↦ (hp g).symm.trans (CoverRing.polynomial_apply s g p).symm]
  exact Subtype.prop _

theorem matrix_dense (hs : ClassicalCover s)
    {f g : G → ℂ} (hf : MatrixMap s f) (hg : MatrixMap s g)
    (h : ∀ k : s.realCompact, f k.val = g k.val) : f = g := by
  have he {u : G → ℂ} (hu : MatrixMap s u) : SheetCoefficient s u := by
    obtain ⟨p,hp⟩ := matrix_polynomial hu
    exact ⟨0,p,fun k ↦ by rw [map_zero,zero_add,hp]⟩
  exact funext fun k ↦ sub_eq_zero.mp
    (((he hf).sub (he hg)).dense hs.sheets (fun x ↦ sub_eq_zero.mpr (h x)) k)

theorem matrix_finite [TopologicalSpace s.realCompact] [IsTopologicalGroup s.realCompact]
    {f : G → ℂ} (hf : MatrixMap s f) (u : C(s.realCompact,ℂ))
    (he : ∀ k : s.realCompact, u k = f k.val) :
    FiniteDimensional ℂ (Howe.orbit (left s.realCompact) u) := by
  obtain ⟨P,hP,h⟩ := hf.translates
  obtain ⟨U,_,hU⟩ := HC.finite_values hP
  let L : (G → ℂ) →ₗ[ℂ] (s.realCompact → ℂ) :=
    ⟨⟨fun v k ↦ v k.val,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  let j := FunLike.coeLinearMap ℂ C(s.realCompact,ℂ)
  have hj : Howe.orbit (left s.realCompact) u ≤ (U.map L).comap j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨_,hU (Infinitesimal.point (s.rep k.val⁻¹).toLinearMap),?_⟩
    rw [h]
    exact funext fun x ↦ (he (k⁻¹*x)).symm
  let e := (j.comp (Howe.orbit (left s.realCompact) u).subtype).codRestrict
    (U.map L) (fun x ↦ hj x.prop)
  exact FiniteDimensional.of_injective e (by
    intro v w hv
    exact Subtype.ext (ContinuousMap.ext fun x ↦ congrFun (congrArg Subtype.val hv) x))

end BMSZ.Theory.LeviExtension.CompactBase
