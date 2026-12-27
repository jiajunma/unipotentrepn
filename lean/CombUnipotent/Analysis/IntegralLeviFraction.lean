import CombUnipotent.Analysis.IntegralLeviBijection

/-! # Rational one-parameter matrix coefficients -/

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


open Polynomial

def FracOn (Ω : Set ℂ) (f : ℂ → ℂ) := ∃ p q : Polynomial ℂ, ∀ z ∈ Ω,
  q.eval z ≠ 0 ∧ f z = p.eval z / q.eval z

namespace FracOn

theorem const (Ω : Set ℂ) (a : ℂ) : FracOn Ω (fun _ ↦ a) :=
  ⟨Polynomial.C a,1,by simp⟩

theorem var (Ω : Set ℂ) : FracOn Ω (fun z ↦ z) := ⟨X,1,by simp⟩

theorem congr (h : FracOn Ω f) (hu : ∀ z ∈ Ω, f z = g z) : FracOn Ω g := by
  obtain ⟨p,q,hp⟩ := h
  exact ⟨p,q,fun z hz ↦ ⟨(hp z hz).1,(hu z hz).symm.trans (hp z hz).2⟩⟩

theorem add (h : FracOn Ω f) (k : FracOn Ω g) : FracOn Ω (fun z ↦ f z + g z) := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨r,s,hr⟩ := k
  refine ⟨p*s+q*r,q*s,fun z hz ↦ ?_⟩
  obtain ⟨hu,hf⟩ := hp z hz
  obtain ⟨hv,hg⟩ := hr z hz
  simp only [eval_mul,eval_add,eval_mul,eval_mul,hf,hg]
  exact ⟨mul_ne_zero hu hv,by field_simp⟩

theorem sub (h : FracOn Ω f) (k : FracOn Ω g) : FracOn Ω (fun z ↦ f z - g z) := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨r,s,hr⟩ := k
  refine ⟨p*s-q*r,q*s,fun z hz ↦ ?_⟩
  obtain ⟨hu,hf⟩ := hp z hz
  obtain ⟨hv,hg⟩ := hr z hz
  simp only [eval_mul,eval_sub,eval_mul,eval_mul,hf,hg]
  exact ⟨mul_ne_zero hu hv,by field_simp⟩

theorem mul (h : FracOn Ω f) (k : FracOn Ω g) : FracOn Ω (fun z ↦ f z * g z) := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨r,s,hr⟩ := k
  refine ⟨p*r,q*s,fun z hz ↦ ?_⟩
  obtain ⟨hu,hf⟩ := hp z hz
  obtain ⟨hv,hg⟩ := hr z hz
  simp only [eval_mul,eval_mul,hf,hg]
  exact ⟨mul_ne_zero hu hv,div_mul_div_comm _ _ _ _⟩

theorem div (h : FracOn Ω f) (k : FracOn Ω g) (hne : ∀ z ∈ Ω, g z ≠ 0) :
    FracOn Ω (fun z ↦ f z / g z) := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨r,s,hr⟩ := k
  refine ⟨p*s,q*r,fun z hz ↦ ?_⟩
  obtain ⟨hu,hf⟩ := hp z hz
  obtain ⟨hv,hg⟩ := hr z hz
  have he := hne z hz
  rw [hg] at he
  simp only [eval_mul,eval_mul,hf,hg]
  exact ⟨mul_ne_zero hu (left_ne_zero_of_mul (by simpa only [div_eq_mul_inv] using he :
    r.eval z * (s.eval z)⁻¹ ≠ 0)),by simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]⟩

theorem sum {F : ι → ℂ → ℂ} (S : Finset ι) (h : ∀ i, FracOn Ω (F i)) :
    FracOn Ω (fun z ↦ ∑ i ∈ S, F i z) := by
  induction S using Finset.induction_on with
  | empty => simpa using const Ω 0
  | insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod {F : ι → ℂ → ℂ} (S : Finset ι) (h : ∀ i, FracOn Ω (F i)) :
    FracOn Ω (fun z ↦ ∏ i ∈ S, F i z) := by
  induction S using Finset.induction_on with
  | empty => simpa using const Ω 1
  | insert i S hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem differentiable (h : FracOn Ω f) (ha : Ω ∈ 𝓝 a) : DifferentiableAt ℂ f a := by
  obtain ⟨p,q,hp⟩ := h
  exact (p.differentiableAt.fun_div q.differentiableAt (hp a (mem_of_mem_nhds ha)).1).congr_of_eventuallyEq
    (Filter.mem_of_superset ha fun z hz ↦ (hp z hz).2)

theorem constant (h : FracOn Ω f) (hΩ : Ω ∈ 𝓝 0) (ha : a ∈ Ω)
    (hf : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt f 0 z) : f a = f 0 := by
  obtain ⟨p,q,hp⟩ := h
  have he : p = Polynomial.C (f 0) * q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds 0
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hf
    let B := Metric.ball (0:ℂ) r
    have hv (x : ℂ) (hx : x ∈ B) : HasDerivAt f 0 x := hb hx
    filter_upwards [hΩ,Metric.ball_mem_nhds (0:ℂ) hr] with z hz hu
    have h₀ : f z = f 0 := (convex_ball (0:ℂ) r).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℂ) (fun x hx ↦ (hv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [fderivWithin_of_isOpen Metric.isOpen_ball hx,
        (hv x hx).hasFDerivAt.fderiv];simp) hu (Metric.mem_ball_self hr)
    rw [eval_mul,eval_C,← h₀,(hp z hz).2,div_mul_cancel₀ _ (hp z hz).1]
  rw [(hp a ha).2,he,eval_mul,eval_C,mul_div_cancel_right₀ _ (hp a ha).1]

end FracOn

end BMSZ.Analysis.SectionTen.Moment.Cycle
