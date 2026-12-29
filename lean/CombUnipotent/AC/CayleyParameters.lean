import CombUnipotent.AC.JointTests
import CombUnipotent.AC.FiniteCharts
import CombUnipotent.AC.FullChart

/-! # The inverse Cayley map in the compact complex Lie algebra -/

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

/-- A chart is determined by the invertibility of the sum.
The image of the inverse transform respects the actual grading. -/
theorem inverse_cayley (g : Q.complexK) (h : NoMinus g.val) :
    ∃ u : Q.k, LinearMap.det (1 - u.val) ≠ 0 ∧
      (1 - u.val) * g.val.toLinearMap = 1 + u.val := by
  have hb : Function.Bijective ((1 : Module.End ℂ V) + g.val.toLinearMap) := by
    rw [Function.Bijective,← LinearMap.injective_iff_surjective,and_self]
    apply (injective_iff_map_eq_zero _).mpr
    exact fun v hv ↦ h v (eq_neg_of_add_eq_zero_right hv)
  let e := LinearEquiv.ofBijective _ hb
  let a := (g.val.toLinearMap - 1).comp e.symm.toLinearMap
  have ha (v : V) : a (v + g.val v) = g.val v - v := by
    change (g.val.toLinearMap - 1) (e.symm (e v)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hk : a ∈ Q.k := by
    rw [mem_k]
    constructor
    · intro v w
      obtain ⟨v,rfl⟩ := hb.surjective v
      obtain ⟨w,rfl⟩ := hb.surjective w
      change Q.B (a (v + g.val v)) (w + g.val w) + Q.B (v + g.val v) (a (w + g.val w)) = 0
      rw [ha,ha]
      simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
      rw [g.prop.1 v w]
      ring
    ext v
    obtain ⟨v,rfl⟩ := hb.surjective v
    change Q.theta a (v + g.val v) = a (v + g.val v)
    have hc := (Q.mem_complexK.mp g.prop).2
    rw [theta_apply,map_add,hc,ha,ha,map_sub,hc]
    simp only [Q.S_sq]
  refine ⟨⟨a,hk⟩,?_,?_⟩
  · rw [CayleyArc.unit,Function.Bijective,← LinearMap.injective_iff_surjective,and_self]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨w,rfl⟩ := hb.surjective v
    change w + g.val w - a (w + g.val w) = 0 at hv
    rw [ha,show w + g.val w - (g.val w - w) = (2:ℂ) • w by rw [two_smul]; abel] at hv
    rw [(smul_eq_zero.mp hv).resolve_left two_ne_zero,map_zero]
  ext v
  have ht := ha v
  rw [map_add] at ht
  change g.val v - a (g.val v) = v + a v
  rw [show a (g.val v) = g.val v - v - a v from eq_sub_of_add_eq' ht]
  abel

def forget (t : Q.complexK) : Q.isometryGroup := ⟨t.val,t.prop.1⟩

def chart (t : Q.complexK) : Set (Module.End ℂ V) :=
  {y ∈ matrices Q | (Isometry.determinant (forget t)).val y ≠ 0}

theorem chart_parameters {t : Q.complexK} {y : Module.End ℂ V} (hy : y ∈ chart t) :
    ∃ u : Q.k, LinearMap.det (1 - u.val) ≠ 0 ∧
      (1 - u.val) * y = (1 + u.val) * t.val.toLinearMap := by
  obtain ⟨⟨g,rfl⟩,h⟩ := hy
  have he := Isometry.no_minus (g := forget t) (h := forget g) h
  obtain ⟨u,hu,hg⟩ := inverse_cayley (g * t⁻¹) he
  refine ⟨u,hu,?_⟩
  rw [← hg,mul_assoc]
  change _ = (1-u.val) * ((g*t⁻¹)*t).val.toLinearMap
  rw [inv_mul_cancel_right]

theorem dominant_chart {n : ℕ} {f : Module.End ℂ V → Fin n → ℂ}
    (h : Dominant (matrices Q) f) : ∃ t : Q.complexK, Dominant (chart t) f := by
  obtain ⟨s,hs,he⟩ := finite_opens (fun t : Q.complexK ↦ Isometry.determinant (forget t))
  let := hs.fintype
  obtain ⟨t,ht⟩ := h.cover (fun t : s ↦ chart t.val) (by
    rintro _ ⟨g,rfl⟩
    obtain ⟨t,ht,hn⟩ := he _ g (Isometry.nonzero (forget g))
    exact ⟨⟨t,ht⟩,⟨g,rfl⟩,hn⟩)
  exact ⟨t.val,ht⟩

end BMSZ.AC.Boundary
