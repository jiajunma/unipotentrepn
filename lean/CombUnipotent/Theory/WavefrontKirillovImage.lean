import CombUnipotent.Theory.WavefrontKirillovQuotient

/-! # The middle and vertical images in the parabolic tangent space -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {hp : Isotropic C P} {M : Module.End ℂ (middle C P)}
  (hN : RealElement hp.adapted.space N) (hx : X ∈ hp.realTranslate N)

include hN hx

theorem parabolic_image_coords {x : Chart V} (ht : x ∈ parabolicImage C P X) :
    ∃ (u : orbitTangent hp.adapted.space N) (r : realRadical C P),
      x = middleOperator hp u.val + r.val := by
  obtain ⟨a,ha,rfl⟩ := ht
  obtain ⟨M,hm,R,hr,hR,h⟩ := commutator_mid hN hx ha.1 ha.2
  have h₁ : chart R ∈ realRadical C P := by
    change chart.symm (chart R) ∈ Levi.strict C P ∧ C.IsReal (chart.symm (chart R))
    rw [LinearEquiv.symm_apply_apply]
    exact ⟨hr,hR⟩
  have h₂ : chart M ∈ realLie hp.adapted.space := by
    change RealElement _ (chart.symm (chart M))
    rwa [LinearEquiv.symm_apply_apply]
  refine ⟨⟨_,chart M,h₂,orbitDifferential_eval N M⟩,⟨_,h₁⟩,?_⟩
  change chart (chart.symm a * X - X * chart.symm a) =
    middleOperator hp (chart (M * N - N * M)) + chart R
  rw [h,middleOperator_eval,map_add]

theorem middle_tangent_mod (a : realLie hp.adapted.space) :
    orbitDifferential X (middleOperator hp a.val) -
      middleOperator hp (orbitDifferential N a.val) ∈ realRadical C P := by
  obtain ⟨R,hr,hR,h⟩ := commutator_middle hN hx a.prop
  change orbitDifferential X (chart (hp.diagonal 0 (chart.symm a.val))) -
    middleOperator hp (chart (chart.symm a.val * N - N * chart.symm a.val)) ∈ _
  rw [orbitDifferential_eval,middleOperator_eval,h,map_add,add_sub_cancel_left]
  change chart.symm (chart R) ∈ Levi.strict C P ∧ C.IsReal (chart.symm (chart R))
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨hr,hR⟩

theorem middle_tangent (hr : realRadical C P ≤ parabolicImage C P X)
    (u : orbitTangent hp.adapted.space N) : middleOperator hp u.val ∈ parabolicImage C P X := by
  let a := orbitLift _ _ u
  have h := hr (middle_tangent_mod hN hx a)
  have h₁ := (blocks_parabolic hp) (middleOperator_block hp a.prop)
  have h₂ := (parabolicImage C P X).sub_mem (show
    orbitDifferential X (middleOperator hp a.val) ∈ parabolicImage C P X from ⟨_,h₁,rfl⟩) h
  rw [sub_sub_cancel,orbitLift_right] at h₂
  exact h₂

end BMSZ.Theory.WavefrontRow.Incidence.Germs
