import CombUnipotent.Analysis.IntegralLeviSpace

/-! # Projective constancy along rational arcs of the isotropy group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}


theorem FracOn.shift (h : FracOn Ω f) (a : ℂ) :
    FracOn {z | a+z ∈ Ω} (fun z ↦ f (a+z)) := by
  obtain ⟨p,q,hp⟩ := h
  refine ⟨p.comp (Polynomial.C a + Polynomial.X),q.comp (Polynomial.C a + Polynomial.X),
    fun z hz ↦ ?_⟩
  simpa only [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    using hp (a+z) hz

omit [FiniteDimensional ℂ V] in
theorem RationalEnd.shift {p : ℂ → Module.End ℂ V} (h : RationalEnd Ω p) (a : ℂ) :
    RationalEnd {z | a+z ∈ Ω} (fun z ↦ p (a+z)) := fun v φ ↦ (h v φ).shift a

open Graded.Levi

namespace AdmissibleSpace
variable {r : ℂ → isotropy C x} (R : AdmissibleSpace s x Y)

theorem along (h : RationalEnd Ω (fun z ↦ (r z).val.toLinearMap))
    (h' : RationalEnd Ω (fun z ↦ ((r z)⁻¹).val.toLinearMap))
    (ha : Ω ∈ 𝓝 a) (L : Module.End ℂ Y) (v : Y) (φ : Module.Dual ℂ Y) :
    HasDerivAt (fun z ↦ φ ((R.rep (r z) * L * R.rep (r z)⁻¹) v)) 0 a := by
  let u (z : ℂ) := (r a)⁻¹ * r (a+z)
  let U := {z | a+z ∈ Ω}
  have hu : RationalEnd U (fun z ↦ (u z).val.toLinearMap) :=
    (RationalEnd.const _ ((r a)⁻¹).val.toLinearMap).mul (h.shift a)
  have hv : RationalEnd U (fun z ↦ ((u z)⁻¹).val.toLinearMap) := by
    simp only [u,mul_inv_rev,inv_inv]
    exact (h'.shift a).mul (RationalEnd.const _ (r a).val.toLinearMap)
  have hU : U ∈ 𝓝 0 := by
    have ht : Tendsto (fun z : ℂ ↦ a+z) (𝓝 0) (𝓝 a) := by
      simpa [ContinuousAt] using (show ContinuousAt (fun z : ℂ ↦ a+z) 0 by fun_prop)
    exact ht ha
  have h₀ := R.variation hu hv (by simp [u]) hU L
  have he := (((Variation.const (R.rep (r a))).product h₀).product
    (Variation.const (R.rep (r a)⁻¹))) v φ
  have eq (z : ℂ) : R.rep (r a) * (R.rep (u z) * L * R.rep (u z)⁻¹) * R.rep (r a)⁻¹ =
      R.rep (r (a+z)) * L * R.rep (r (a+z))⁻¹ := by
    have h₁ : r a * u z = r (a+z) := mul_inv_cancel_left _ _
    rw [← mul_assoc,← mul_assoc,← map_mul,h₁,mul_assoc,← map_mul,← mul_inv_rev,h₁]
  simp only [eq,zero_mul,mul_zero,add_zero,LinearMap.zero_apply,map_zero] at he
  have h₁ := HasDerivAt.comp_sub_const (f := fun z ↦
    φ ((R.rep (r (a+z)) * L * R.rep (r (a+z))⁻¹) v)) (f' := 0) a a (by
      rw [sub_self];exact he)
  simpa using h₁

theorem arc (h : RationalEnd Ω (fun z ↦ (r z).val.toLinearMap))
    (h' : RationalEnd Ω (fun z ↦ ((r z)⁻¹).val.toLinearMap))
    (h₀ : r 0 = 1) (hΩ : Ω ∈ 𝓝 0) (h₁ : 1 ∈ Ω) (L : Module.End ℂ Y) :
    R.rep (r 1) * L * R.rep (r 1)⁻¹ = L := by
  have hu := ((R.rational h).mul (RationalEnd.const _ L)).mul
    (R.rational (r := fun z ↦ (r z)⁻¹) h')
  apply LinearMap.ext
  intro v
  apply (Module.finBasis ℂ Y).ext_elem
  intro i
  let φ := (Module.finBasis ℂ Y).coord i
  have he := (hu v φ).constant hΩ h₁ (by
    filter_upwards [eventually_eventually_nhds.mpr hΩ] with a ha
    exact R.along h h' ha L v φ)
  simp only [h₀,map_one,inv_one,mul_one,one_mul] at he
  exact he

end AdmissibleSpace

end BMSZ.Analysis.SectionTen.Moment.Cycle
