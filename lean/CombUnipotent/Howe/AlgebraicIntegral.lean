import CombUnipotent.Analysis.ThetaSaturation
import CombUnipotent.Analysis.IntegralFockAverage

/-!
# Convolution of a compact test with an algebraic orbit

Finite orbit span and weak continuity suffice for vector integration.
Right translation of the test corresponds to the given group action
on its convolution against the inverse orbit.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap MeasureTheory Moment.Fock QuotientDual StarExact
open scoped Classical

variable {K X Y : Type} [Group K] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
  [Module ℂ Y] {r : K →* Module.End ℂ X}

def rightShift (K : Type) [Group K] : K →* Module.End ℂ (K → ℂ) where
  toFun t := {
    toFun f k := f (k*t)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun f ↦ funext fun k ↦ congrArg f (mul_one k)
  map_mul' a b := LinearMap.ext fun f ↦ funext fun k ↦ congrArg f (mul_assoc k a b).symm
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk]

theorem orbit_average (dk : Measure K) [IsFiniteMeasure dk] (hc : weakContinuous r)
    (x : X) [FiniteDimensional ℂ (orbit r x)] {f : K → ℂ} (hf : Continuous f) :
    ∃ y ∈ orbit r x, ∀ l : Dual ℂ X, l y = ∫ k, f k * l (r k⁻¹ x) ∂dk := by
  have h : FiniteMap (fun k ↦ f k • r k⁻¹ x) := by
    apply FiniteMap.of_finite (orbit r x) (fun k ↦ Submodule.smul_mem _ _ (mem_orbit _ _ _))
    intro l
    simp only [map_smul,smul_eq_mul]
    exact hf.mul ((hc x l).comp continuous_inv)
  obtain ⟨y,hy⟩ := h.exists_integral dk
  simp only [map_smul,smul_eq_mul] at hy
  refine ⟨y,?_,hy⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro l hl
  have hz (k) : l (r k x) = 0 :=
    ((orbit r x).mem_dualAnnihilator l).mp hl _ (mem_orbit _ _ _)
  simp only [hy,hz,mul_zero,integral_zero]

theorem orbit_intertwiner [dk.IsMulRightInvariant] (hc : weakContinuous r)
    (x : X) [FiniteDimensional ℂ (orbit r x)] (S : Submodule ℂ (K → ℂ))
    (hs : ∀ f : S, Continuous f.val)
    (ht : ∀ k f, f ∈ S → rightShift K k f ∈ S) :
    ∃ T : S →ₗ[ℂ] X, (∀ k f, T (restrictAction (rightShift K) S ht k f) = r k (T f)) ∧
      ∀ f : S, T f ∈ orbit r x ∧ ∀ l : Dual ℂ X, l (T f) = ∫ k, f.val k * l (r k⁻¹ x) ∂dk := by
  choose v hv he using fun f : S ↦ orbit_average dk hc x (hs f)
  have hi (l : Dual ℂ X) (f : S) : Integrable (fun k ↦ f.val k * l (r k⁻¹ x)) dk :=
    ((hs f).mul ((hc x l).comp continuous_inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let T : S →ₗ[ℂ] X := {
    toFun := v
    map_add' f g := by
      apply dual_ext
      intro l
      simp only [map_add,he,Submodule.coe_add,Pi.add_apply,add_mul,integral_add (hi l f) (hi l g)]
    map_smul' a f := by
      apply dual_ext
      intro l
      simp only [map_smul,he,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
        RingHom.id_apply,mul_assoc,integral_const_mul] }
  refine ⟨T,?_,fun f ↦ ⟨hv f,he f⟩⟩
  intro a f
  apply dual_ext
  intro l
  change l (v _) = (l.comp (r a)) (v f)
  rw [he,he,← integral_mul_right_eq_self (fun k ↦ f.val k * (l.comp (r a)) (r k⁻¹ x)) a]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k ↦ ?_
  change f.val (k*a) * l (r k⁻¹ x) = f.val (k*a) * l ((r a * r (k*a)⁻¹) x)
  rw [← map_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

end BMSZ.Analysis.SectionTen.HarishChandra
