import CombUnipotent.Theory.WavefrontKirillovRegular

/-! # The explicit tangent isomorphism and the change of orbit dimension -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (Isotropic.middle C P)}

variable {hp : Isotropic C P} (h : TangentRegular hp N X)

theorem tangentSum_onto (hN : RealElement hp.adapted.space N) (hx : X ∈ hp.realTranslate N)
    (x : orbitTangent C X) : ∃ p : TangentCoordinates hp N, tangentSum hp N X p = x.val := by
  obtain ⟨a,ha,he⟩ := x.prop
  obtain ⟨⟨l,r,z⟩,h₀⟩ := (wittEquiv hp).surjective ⟨a,ha⟩
  have h₁ : l.val + r.val + cartanOnChart C z.val = a := congrArg Subtype.val h₀
  have h₂ : a - compactLift C P z ∈ parabolicLie C P := by
    rw [← h₁,compactLift_eq,add_sub_add_right_eq_sub]
    exact (parabolicLie C P).sub_mem ((parabolicLie C P).add_mem
      (blocks_parabolic hp l.prop) (radical_parabolic C P r.prop)) (radical_parabolic C P z.prop)
  obtain ⟨u,s,hu⟩ := parabolic_image_coords hN hx
    (show orbitDifferential X (a - compactLift C P z) ∈ parabolicImage C P X from ⟨_,h₂,rfl⟩)
  refine ⟨(s,u,z),?_⟩
  change middleOperator hp u.val + s.val + orbitDifferential X (compactLift C P z) = x.val
  rw [← hu,map_sub,sub_add_cancel,he]

def TangentRegular.iso : TangentCoordinates hp N ≃ₗ[ℝ] orbitTangent C X :=
  LinearEquiv.ofBijective
    ((tangentSum hp N X).codRestrict _ (tangentSum_mem h.middle h.translate h.vertical))
    ⟨fun _ _ eq ↦ tangentSum_injective h.middle h.translate h.vertical h.central
       (congrArg Subtype.val eq),
     fun x ↦ by
       obtain ⟨p,he⟩ := tangentSum_onto h.middle h.translate x
       exact ⟨p,Subtype.ext he⟩⟩

theorem TangentRegular.iso_apply (p : TangentCoordinates hp N) :
    (h.iso p).val = middleOperator hp p.2.1.val + p.1.val +
      orbitDifferential X (compactLift C P p.2.2) := rfl

include h in
theorem TangentRegular.dimension :
    finrank ℝ (orbitTangent C X) = finrank ℝ (orbitTangent hp.adapted.space N) +
      2 * radicalDimension C P := by
  rw [← h.iso.finrank_eq]
  simp only [TangentCoordinates,finrank_prod,radicalDimension]
  omega

include h in
theorem TangentRegular.half_dimension :
    finrank ℝ (orbitTangent C X) / 2 = finrank ℝ (orbitTangent hp.adapted.space N) / 2 +
      radicalDimension C P := by
  rw [h.dimension]
  omega

end BMSZ.Theory.WavefrontRow.Incidence.Germs
