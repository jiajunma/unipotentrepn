import CombUnipotent.Theory.WavefrontSecantProjection

/-! # Injective tangent projection on a neighbourhood in one orbit -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] groupTopology groupTopologicalGroup

theorem secant_bound {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace F] (K : Submodule ℝ E)
    (A : F × F → E →L[ℝ] E) (ha : Continuous A) (e : F)
    (he : A (e,e) = (2 : ℝ) • ContinuousLinearMap.id ℝ E) :
    ∃ U ∈ 𝓝 e, ∀ g ∈ U, ∀ h ∈ U, ‖secantError K (A (g,h))‖ < 2 := by
  let f (p : F × F) := ‖secantError K (A p)‖
  have hc : Continuous f := ((secantError_continuous _).comp ha).norm
  have h : f (e,e) < 2 := by
    unfold f
    rw [he,secantError_scalar,norm_zero]
    norm_num
  obtain ⟨U,hU,V,hV,hh⟩ := mem_nhds_prod_iff.mp ((isOpen_lt hc continuous_const).mem_nhds h)
  exact ⟨U ∩ V,inter_mem hU hV,fun _ hg _ hh' ↦ hh ⟨hg.1,hh'.2⟩⟩

theorem orbit_projection_inj {z : RealClasses C zs} (hx : chart X ∈ stratum z) :
    ∃ U : Set (Chart V), IsOpen U ∧ chart X ∈ U ∧
      Set.InjOn (orbitTangent C X).orthogonalProjectionOnto (U ∩ stratum z) := by
  obtain ⟨B,hB,he⟩ := secant_bound (orbitTangent C X)
    (fun p : C.realGroup × C.realGroup ↦ secantOperator p.1 p.2)
    (secantOperator_continuous C) 1 (secantOperator_one C)
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp (orbit_lift ⟨chart X,hx⟩ hB)
  refine ⟨U,ho,hm,?_⟩
  intro x hx' y hy' h
  obtain ⟨g,hg,rfl⟩ := hU hx'.1 hx'.2
  obtain ⟨k,hk,rfl⟩ := hU hy'.1 hy'.2
  exact sub_eq_zero.mp (projection_eq_zero _ (he g hg k hk) (secant_mem g k X)
    (by rw [map_sub,h,sub_self]))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
