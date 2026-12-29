import CombUnipotent.AC.Annihilator

/-! # Trace points for the word filtration of the full skew Lie algebra -/

noncomputable section
namespace BMSZ.AC.Symbols
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}
attribute [local instance 2000] LieRing.ofAssociativeRing
open BMSZ.Theory.MixedBound UniversalEnvelopingAlgebra
variable [FiniteDimensional ℂ V]

/-- The trace map is injective on the whole skew algebra, including
the zero algebra and the even orthogonal case. -/
theorem trace_inj : Set.InjOn (tracePoint Q) Q.g := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  have hm := Q.g.sub_mem hx hy
  by_contra hn
  have ht := Q.trace_cartan_neg hm hn
  let a : matrixLie Q := ⟨_,Q.theta_mem_g (Q.sigma_mem_g hm)⟩
  have hz : LinearMap.trace ℂ V (a.val * (x-y)) = 0 := by
    rw [LinearMap.trace_mul_comm,sub_mul,map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun he a)
  rw [hz,Complex.zero_re] at ht
  exact lt_irrefl _ ht

abbrev algebra (Q : ClassicalSpace V) := UniversalEnvelopingAlgebra ℂ (matrixLie Q)
abbrev pbw (Q : ClassicalSpace V) := (AV.enveloping (matrixLie Q)).filt

/-- Use the defining representation only to extend the trace covector
to words of length at most one. -/
def point (Q : ClassicalSpace V) (x : Module.End ℂ V) : Dual ℂ (pbw Q).V :=
  ((LinearMap.trace ℂ V).comp (LinearMap.mul ℂ _ x)).comp
    ((lift ℂ (matrixLie Q).incl).toLinearMap.comp (pbw Q).V.subtype)

theorem restrict_point (Q : ClassicalSpace V) (x : Module.End ℂ V) :
    (point Q x).comp (AV.enveloping (matrixLie Q)).gen = tracePoint Q x := by
  apply LinearMap.ext
  intro a
  change LinearMap.trace ℂ V (x * (lift ℂ (matrixLie Q).incl (ι ℂ a))) = _
  rw [lift_ι_apply]
  rfl

theorem word {w : algebra Q} (hw : w ∈ (pbw Q).V) :
    ∃ (c : ℂ) (a : matrixLie Q), w = c • (1 : algebra Q) + ι ℂ a := by
  rw [pbw,(AV.enveloping (matrixLie Q)).span] at hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨a,rfl⟩
    · exact ⟨1,0,by rw [one_smul,map_zero,add_zero]⟩
    · exact ⟨0,a,by rw [zero_smul,zero_add]; rfl⟩
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,a,rfl⟩ := hx
    obtain ⟨d,b,rfl⟩ := hy
    exact ⟨c+d,a+b,by rw [add_smul,map_add]; abel⟩
  | smul r w _ hw =>
    obtain ⟨c,a,rfl⟩ := hw
    exact ⟨r*c,r • a,by rw [smul_add,smul_smul,map_smul]⟩

theorem at_word {w : (pbw Q).V} {c : ℂ} {a : matrixLie Q}
    (hw : w.val = c • (1 : algebra Q) + ι ℂ a)
    {x : Module.End ℂ V} (hx : x ∈ Q.p) :
    point Q x w = LinearMap.trace ℂ V (Q.noncompactPart a.val * x) := by
  change LinearMap.trace ℂ V (x * lift ℂ (matrixLie Q).incl w.val) = _
  rw [hw,map_add,map_smul,map_one,lift_ι_apply,mul_add,mul_smul_comm,mul_one,
    map_add,map_smul,Q.trace_g hx.1,smul_zero,zero_add,LinearMap.trace_mul_comm]
  have h := Q.trace_k_p (Q.compactPart_mem a.prop) hx
  have he := congrArg (fun z ↦ LinearMap.trace ℂ V (z * x)) (Q.cartan_sum a.val)
  rw [add_mul,map_add,h,zero_add] at he
  exact he.symm

end BMSZ.AC.Symbols
