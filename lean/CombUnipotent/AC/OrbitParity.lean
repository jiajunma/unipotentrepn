import CombUnipotent.AC.AlternatingRange
import CombUnipotent.AC.CartanEstimate

/-! # The infinitesimal alternating form for the full isometry orbit -/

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

theorem skew_perfect (Q : ClassicalSpace V) : Perfect Q.g := by
  intro x hx h
  by_contra hn
  have ht := Q.trace_cartan_neg hx hn
  rw [h _ (Q.theta_mem_g (Q.sigma_mem_g hx)),Complex.zero_re] at ht
  exact lt_irrefl _ ht

theorem full_image {x : Module.End ℂ V} (hx : x ∈ Q.g) : tangent Q.g x ≤ Q.g := by
  rintro _ ⟨y,hy,rfl⟩
  exact (AC.bracket (Q := Q) ⟨x,hx⟩ ⟨y,hy⟩).prop

/-- The radical on the entire skew algebra, including its centre. -/
theorem mixed_radical (x y : Q.g) :
    y ∈ LinearMap.ker (mixed x.val Q.g Q.g) ↔ Commute x.val y.val := by
  constructor
  · intro h
    have hm : x.val*y.val - y.val*x.val ∈ Q.g := (AC.bracket (Q := Q) x y).prop
    change x.val*y.val = y.val*x.val
    apply sub_eq_zero.mp
    apply skew_perfect Q _ hm
    intro w hw
    rw [LinearMap.trace_mul_comm]
    have he := LinearMap.mem_ker.mp h
    exact DFunLike.congr_fun he (⟨w,hw⟩ : Q.g)
  intro h
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  change LinearMap.trace ℂ V ((x.val*y.val - y.val*x.val)*z.val) = 0
  rw [h.eq,sub_self,zero_mul,map_zero]

theorem full_even {x : Module.End ℂ V} (hx : x ∈ Q.g) : rankAt Q.g x % 2 = 0 := by
  let B := mixed x Q.g Q.g
  rw [← paired_rank (full_image hx) (skew_perfect Q) B (fun _ _ ↦ Or.inl rfl)]
  exact skew_range_even B (mixed_skew x)

/-- Dimension and tests use the full group, with both components in
the very even case. The partition need not be reduced. -/
def shapeDimension (Q : ClassicalSpace V) (ys : DualPart) :=
  dim (tracePoint Q '' shape Q ys)

theorem even_shape {ys : DualPart} (hy : (shape Q ys).Nonempty) :
    shapeDimension Q ys % 2 = 0 ∧ TestBound (shape Q ys) (shapeDimension Q ys) := by
  obtain ⟨x,hx⟩ := hy
  obtain ⟨hd,ht⟩ := (dimensions Q x hx.1).2.2
  unfold shapeDimension
  rw [shape_orbit hx,hd]
  exact ⟨full_even hx.1,ht⟩

end BMSZ.AC.Boundary
