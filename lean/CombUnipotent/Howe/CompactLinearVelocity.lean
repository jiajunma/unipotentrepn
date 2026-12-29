import CombUnipotent.Howe.SheetVelocity
import CombUnipotent.Howe.VacuumCurve

/-!
# Linearity of compact derivatives in the ambient matrix direction

A single linear functional works on every lifted complex curve through
the identity with continuous vacuum. The square of the vacuum has
polynomial entries. Its derivative determines the derivative on either
cover since the vacuum is one at the identity.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit ClassicalSpace.PolarOrbit.Infinitesimal
open Filter Topology

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {f g : G → ℂ}

def MatrixDifferential (s : Cover G Q) (f : G → ℂ) : Prop :=
  ∃ L : Coordinate V, ∀ (a : Module.End ℂ V) (c : ℂ → G), Curve s 0 a c →
    ContinuousAt (fun z ↦ s.vacuum (c z)) 0 → HasDerivAt (fun z ↦ f (c z)) (L a) 0

namespace MatrixDifferential

theorem add (hf : MatrixDifferential s f) (hg : MatrixDifferential s g) :
    MatrixDifferential s (fun u ↦ f u + g u) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨M,hM⟩ := hg
  exact ⟨L+M,fun a c h v ↦ (hL a c h v).fun_add (hM a c h v)⟩

theorem mul (hf : MatrixDifferential s f) (hg : MatrixDifferential s g) :
    MatrixDifferential s (fun u ↦ f u * g u) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨M,hM⟩ := hg
  refine ⟨g 1 • L + f 1 • M,fun a c h v ↦ ?_⟩
  have hd := (hL a c h v).fun_mul (hM a c h v)
  simpa only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h.origin,
    mul_comm (L a)] using hd

variable [FiniteDimensional ℂ V]

theorem polynomial (s : Cover G Q) (p : Poly V) :
    MatrixDifferential s (fun u ↦ ev (s.rep u).toLinearMap p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    simp only [ev,MvPolynomial.eval_C]
    exact ⟨0,fun _ _ _ _ ↦ hasDerivAt_const _ _⟩
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p u hp =>
    simp only [map_mul,ev,MvPolynomial.eval_X]
    exact hp.mul ⟨u,fun _ _ h _ ↦ curve_entry h u⟩

theorem root_derivative {f : ℂ → ℂ} {a : ℂ} (h : f 0 = 1) (v : ContinuousAt f 0)
    (hd : HasDerivAt (fun z ↦ f z ^ 2) a 0) :
    HasDerivAt f ((2 : ℂ)⁻¹ * a) 0 := by
  have e : f =ᶠ[𝓝 (0:ℂ)] fun z ↦ Complex.sqrt (f z ^ 2) := by
    have h₀ : 0 < (f 0).re := by rw [h,Complex.one_re]; exact one_pos
    filter_upwards [v.re.eventually (lt_mem_nhds h₀)] with z hz
    exact (Complex.sq_cpow_two_inv hz).symm
  have hu : f 0 ^ 2 ∈ Complex.slitPlane := by rw [h,one_pow]; simp
  have hh := (Complex.hasDerivAt_sqrt hu).comp (h := fun z ↦ f z ^ 2) 0 hd
  apply HasDerivAt.congr_of_eventuallyEq _ e
  rw [h,one_pow,Complex.one_cpow,one_div] at hh
  exact hh

theorem vacuum (hs : ClassicalCover s) : MatrixDifferential s s.vacuum := by
  obtain ⟨p,hp⟩ := hs.square
  obtain ⟨L,hL⟩ := polynomial s p
  refine ⟨(2:ℂ)⁻¹ • L,fun a c h v ↦ ?_⟩
  have hd : HasDerivAt (fun z ↦ s.vacuum (c z) ^ 2) (L a) 0 := by
    simpa only [hp] using hL a c h v
  exact root_derivative (by rw [h.origin,map_one]) v hd

theorem coefficient (hs : ClassicalCover s) (hf : SheetCoefficient s f) :
    MatrixDifferential s f := by
  obtain ⟨p,q,e⟩ := hf
  have H := (polynomial s p).add ((vacuum hs).mul (polynomial s q))
  have hm : MatrixDifferential s (fun g ↦ s.vacuum g * f g) := by
    simpa only [e] using H
  obtain ⟨L,hL⟩ := hm
  obtain ⟨M,hM⟩ := vacuum hs
  refine ⟨L - f 1 • M,fun a c h v ↦ ?_⟩
  have hd := (hL a c h v).fun_div (hM a c h v) (s.vacuum_ne _)
  simpa only [mul_div_cancel_left₀ _ (s.vacuum_ne _),h.origin,map_one,mul_one,one_mul,
    one_pow,div_one,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] using hd

end MatrixDifferential

theorem compact_curve [FiniteDimensional ℂ V] (h : ClassicalCover s) (a : Q.k) :
    ∃ c : ℂ → G, Curve s 0 a.val c ∧ ContinuousAt (fun z ↦ s.vacuum (c z)) 0 := by
  have hp : a.val ∈ central Q 0 := mem_central.mpr ⟨a.prop,Commute.zero_right _⟩
  obtain ⟨k,hk⟩ := curve_exists s hp
  obtain ⟨c,hc,e⟩ := h.sheets.curve_root hk
  refine ⟨c,hc,?_⟩
  obtain ⟨p,hp⟩ := h.square
  have hu : ContinuousAt (fun z ↦ s.vacuum (k z) ^ 2) 0 := by
    simpa only [hp] using curve_polynomial hk p
  have he : s.vacuum (k 0) ^ 2 ∈ Complex.slitPlane := by
    rw [hk.origin,map_one,one_pow]; simp
  have hd : ContinuousAt (fun z ↦ Complex.sqrt (s.vacuum (k z) ^ 2)) 0 :=
    (Complex.hasDerivAt_sqrt he).continuousAt.comp (f := fun z ↦ s.vacuum (k z) ^ 2) hu
  exact hd.congr e.symm

end BMSZ.AC
