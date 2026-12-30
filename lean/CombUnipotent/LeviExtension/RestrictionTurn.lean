import CombUnipotent.LeviExtension.RestrictionFinite

/-! # Inverse restriction exchanges the two conventions for translation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct


open Analysis Analysis.OpenCell
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

def turn (K : Type) [Group K] [TopologicalSpace K] :
    C(K,ℂ) →ₗ[ℂ] (K → ℂ) where
  toFun f x := f x⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup K] in
theorem turn_injective : Function.Injective (turn K) := by
  intro f g h
  ext x
  have hx : f (x⁻¹)⁻¹ = g (x⁻¹)⁻¹ := congrFun h x⁻¹
  rwa [inv_inv] at hx

theorem turn_left (k x : K) (u : C(K,ℂ)) :
    turn K (left K k u) x = turn K u (x*k) := by
  change u (k⁻¹*x⁻¹) = u (x*k)⁻¹
  rw [mul_inv_rev]

theorem turn_finite (u : C(K,ℂ)) :
    FiniteDimensional ℂ (Howe.orbit (left K) u) ↔ QuotientDual.FiniteKernel (turn K u) := by
  let L := Howe.orbit (left K) u
  let R := Submodule.span ℂ (Set.range fun a : K ↦ fun x ↦ turn K u (x*a))
  have hm : L.map (turn K) = R := by
    unfold L Howe.orbit R
    rw [Submodule.map_span,← Set.range_comp]
    have he : turn K ∘ (fun a ↦ left K a u) = (fun a x ↦ turn K u (x*a)) :=
      funext fun a ↦ funext fun x ↦ turn_left a x u
    rw [he]
  change FiniteDimensional ℂ L ↔ FiniteDimensional ℂ R
  rw [← hm]
  let e := Submodule.equivMapOfInjective (turn K) turn_injective L
  exact ⟨fun _ ↦ FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective,
    fun _ ↦ FiniteDimensional.of_injective e.toLinearMap e.injective⟩

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} [TopologicalSpace s.realCompact]
  [IsTopologicalGroup s.realCompact] (hc : CompactCoordinates s) (hs : ClassicalCover s)

include hc hs in
theorem inverse_regular_finite (b : CoverRing.ring s) :
    Continuous (fun k : s.realCompact ↦ b.val k.val⁻¹) ∧
      QuotientDual.FiniteKernel (fun k : s.realCompact ↦ b.val k.val⁻¹) :=
  ⟨(realValue hc hs b).continuous.comp continuous_inv,
    (turn_finite _).mp (realValue_finite hc hs b)⟩

include hc hs in
theorem inverse_extend [CompactSpace s.realCompact] [T2Space s.realCompact]
    [SecondCountableTopology s.realCompact] {f : s.realCompact → ℂ}
    (hf : Continuous f) (h : QuotientDual.FiniteKernel f) :
    ∃ b : CoverRing.ring s, ∀ k : s.realCompact, b.val k.val⁻¹ = f k := by
  let u : C(s.realCompact,ℂ) := ⟨fun k ↦ f k⁻¹,hf.comp continuous_inv⟩
  have he : turn s.realCompact u = f := funext fun x ↦ congrArg f (inv_inv x)
  obtain ⟨b,hb,hk⟩ := extend_finite hc hs u ((turn_finite _).mpr (he.symm ▸ h))
  exact ⟨⟨b,hb⟩,fun k ↦ (hk k⁻¹).trans (congrFun he k)⟩

end BMSZ.Theory.LeviExtension.CompactBase
