import CombUnipotent.AC.ActualCurves
import CombUnipotent.AC.OrbitProjection
import CombUnipotent.AC.TraceIdentification

/-! # The lower dimension bound and dominance on translated centralizers -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}

variable [FiniteDimensional ℂ V]

theorem trace_parameters (U : Submodule ℂ (Module.End ℂ V)) (hU : U ≤ Q.g) :
    ∃ a : Fin (finrank ℂ U) → matrixLie Q,
      Function.Surjective fun u : U ↦ test a u.val := by
  let b := finBasis ℂ U
  choose l hl using fun i ↦ (b.coord i).exists_extend (p := U)
  let e := ClassicalOrbit.traceEquiv Q
  let a := fun i ↦ e.symm ((l i).comp (matrixLie Q).subtype)
  refine ⟨a,fun v ↦ ?_⟩
  obtain ⟨u,hu⟩ := b.equivFun.surjective v
  refine ⟨u,?_⟩
  rw [← hu]
  funext i
  let y : matrixLie Q := ⟨u.val,hU u.prop⟩
  have he : LinearMap.trace ℂ V ((a i).val * u.val) = l i u.val :=
    LinearMap.congr_fun (e.apply_symm_apply ((l i).comp (matrixLie Q).subtype)) y
  change LinearMap.trace ℂ V (u.val * (a i).val) = b.coord i u
  rw [LinearMap.trace_mul_comm,he]
  exact LinearMap.congr_fun (hl i) u

theorem orbit_lower {x : Module.End ℂ V} (hx : x ∈ Q.g) :
    rankAt Q.k x ≤ dim (tracePoint Q '' Mode.graded.orbit Q x) := by
  have hU : tangent Q.k x ≤ Q.g := by
    rintro _ ⟨p,hp,rfl⟩
    exact Q.lie_mem_g hx hp.1
  obtain ⟨a,ha⟩ := trace_parameters _ hU
  apply (dim_spec _).1 _ a
  apply test_iff.mpr
  apply Directions.dominant (b := test a x)
  intro v
  obtain ⟨u,hu⟩ := ha v
  obtain ⟨p,hp,he⟩ := u.prop
  obtain ⟨c,hc,h₀,hv⟩ := orbit_curve Q x hp
  refine ⟨c,hc,congrArg _ h₀,fun i ↦ ?_⟩
  rw [he] at hv
  rw [← hu]
  exact Isometry.variation_test hv
    ((LinearMap.trace ℂ V).comp ((LinearMap.mul ℂ _).flip (a i).val))

theorem coset_dominant (x : Module.End ℂ V) (g : Q.complexK)
    {n : ℕ} (f : Module.End ℂ V →ₗ[ℂ] Fin n → ℂ)
    (h : Function.Surjective (fun y : central Q x ↦ f (g.val.toLinearMap * y.val))) :
    Dominant (coset g x) f := by
  apply Directions.dominant (b := f g.val.toLinearMap)
  intro v
  obtain ⟨p,rfl⟩ := h v
  obtain ⟨c,hc,h₀,hv⟩ := coset_curve g p.prop
  exact ⟨c,hc,congrArg _ h₀,fun i ↦ Isometry.variation_test hv ((LinearMap.proj i).comp f)⟩

/-- Issue 212 includes every element of the skew algebra. -/
theorem tangent_coordinates (Q : ClassicalSpace V) : TangentCoordinates Q :=
  fun x hx ↦ ⟨orbit_lower hx,fun g _ ↦ coset_dominant x g⟩

end BMSZ.AC.Boundary
