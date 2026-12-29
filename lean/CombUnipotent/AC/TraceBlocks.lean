import CombUnipotent.AC.OrbitTests

/-! # The off-diagonal blocks and the alternating trace form of a commutator -/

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


open LinearMap

variable {x : Module.End ℂ V}

theorem compact_image (hx : x ∈ Q.p) : tangent Q.k x ≤ Q.p := by
  rintro _ ⟨y,hy,rfl⟩
  change ⁅x,y⁆ ∈ Q.p
  rw [← lie_skew]
  exact Q.p.neg_mem (Q.lie_k_p hy hx)

theorem noncompact_image (hx : x ∈ Q.p) : tangent Q.p x ≤ Q.k := by
  rintro _ ⟨y,hy,rfl⟩
  exact Q.lie_p_p hx hy

variable [FiniteDimensional ℂ V]

theorem noncompact_perfect (Q : ClassicalSpace V) : Perfect Q.p := by
  intro x hx h
  by_contra hn
  have hneg := Q.trace_cartan_neg hx.1 hn
  have hh : Q.theta (Q.sigma x) ∈ Q.p := by
    rw [← Q.sigma_theta,(Q.mem_p.mp hx).2]
    have hs : Q.sigma (-x) = -Q.sigma x := by
      simpa only [neg_one_smul,map_neg,map_one] using Q.sigma_smul (-1) x
    rw [hs]
    apply Q.p.neg_mem
    apply Q.mem_p.mpr
    exact ⟨Q.sigma_mem_g hx.1,by rw [← Q.sigma_theta,(Q.mem_p.mp hx).2,hs]⟩
  rw [h _ hh,Complex.zero_re] at hneg
  exact lt_irrefl _ hneg

omit [FiniteDimensional ℂ V]

/-- The bilinear form at `x` on two subspaces of the skew algebra. -/
def mixed (x : Module.End ℂ V) (U W : Submodule ℂ (Module.End ℂ V)) :
    U →ₗ[ℂ] Dual ℂ W :=
  W.subtype.dualMap.comp
    ((LinearMap.llcomp ℂ _ _ _ (trace ℂ V)).comp
      ((LinearMap.mul ℂ _).comp ((ClassicalSpace.PolarOrbit.Infinitesimal.ad x).comp U.subtype)))

theorem mixed_apply (x : Module.End ℂ V) {U W : Submodule ℂ (Module.End ℂ V)}
    (u : U) (w : W) :
    mixed x U W u w =
      trace ℂ V ((ClassicalSpace.PolarOrbit.Infinitesimal.ad x u.val) * w.val) := rfl

theorem mixed_skew (x : Module.End ℂ V) {U W : Submodule ℂ (Module.End ℂ V)}
    (u : U) (w : W) : mixed x U W u w = -mixed x W U w u := by
  change trace ℂ V ((x*u.val-u.val*x)*w.val) = -trace ℂ V ((x*w.val-w.val*x)*u.val)
  rw [sub_mul,sub_mul,map_sub,map_sub,trace_mul_comm ℂ (x * u.val),
    trace_mul_comm ℂ (x * w.val),← mul_assoc,← mul_assoc,neg_sub]

end BMSZ.AC.Boundary
