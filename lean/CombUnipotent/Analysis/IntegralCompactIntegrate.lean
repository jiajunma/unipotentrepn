import CombUnipotent.Analysis.IntegralCompactImage

/-! # Polynomial matrix coefficients integrated against a continuous compact factor -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk]
  (c : RealMatrix s ρ) {f : K → ℂ}

include c in
theorem functional (hf : Continuous f) :
    ∃ r : Dual ℂ (G → ℂ), ∀ g : G → ℂ, MatrixMap s g →
      r g = ∫ k, g (ρ k)⁻¹ * f k ∂dk := by
  have hi (g : G → ℂ) (hg : MatrixMap s g) :
      Integrable (fun k ↦ g (ρ k)⁻¹ * f k) dk := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply Continuous.mul _ hf
    simpa only [Function.comp_def,map_inv] using (continuous_scalar c hg).comp continuous_inv
  let U := MatrixMap.scalarSpace s
  let T : Dual ℂ U := {
    toFun g := ∫ k, g.val (ρ k)⁻¹ * f k ∂dk
    map_add' g h := by
      simp only [Submodule.coe_add,Pi.add_apply,add_mul,integral_add (hi _ g.prop) (hi _ h.prop)]
    map_smul' a g := by
      simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_assoc,integral_const_mul] }
  obtain ⟨r,hr⟩ := T.exists_extend (p := U)
  exact ⟨r,fun g hg ↦ DFunLike.congr_fun hr ⟨g,hg⟩⟩

variable [FiniteDimensional ℂ V] [dk.IsOpenPosMeasure]

include c in
theorem moment_kernel (hf : Continuous f) (hd : FiniteKernel f)
    (he : ∀ k l, s.rep (ρ k) = s.rep (ρ l) → f k = f l) :
    ∃ p : Poly V, ∀ l, f l = ∫ k, eval (coords s ρ k) p * f (k*l) ∂dk := by
  let S := OpenCell.Kernels.span f
  have : FiniteDimensional ℂ S := hd
  have hs (g : K → ℂ) (hg : g ∈ S) : Continuous g ∧ Function.FactorsThrough g (coords s ρ) := by
    induction hg using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨l,rfl⟩ := hh
      refine ⟨hf.comp (continuous_id.mul continuous_const),fun x y h ↦ he _ _ ?_⟩
      rw [map_mul,map_mul,map_mul,map_mul,coords_eq.mp h]
    | zero => exact ⟨continuous_const,fun _ _ _ ↦ rfl⟩
    | add x y _ _ hx hy =>
      exact ⟨hx.1.add hy.1,fun _ _ h ↦ congrArg₂ (· + ·) (hx.2 h) (hy.2 h)⟩
    | smul a x _ hx =>
      exact ⟨continuous_const.smul hx.1,fun _ _ h ↦ congrArg (a • ·) (hx.2 h)⟩
  let L := (LinearMap.proj (R := ℂ) (φ := fun _ : K ↦ ℂ) 1).comp S.subtype
  obtain ⟨p,hp⟩ := kernel _ _ (real_coords c) dk c.continuous S (fun g hg ↦ (hs g hg).1)
    (fun g hg ↦ (hs g hg).2) L
  refine ⟨p,fun l ↦ ?_⟩
  have h := hp ⟨_,OpenCell.Kernels.translate f l⟩
  change f (1*l) = _ at h
  rwa [one_mul] at h

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
