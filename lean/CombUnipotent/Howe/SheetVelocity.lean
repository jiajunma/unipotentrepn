import CombUnipotent.Howe.CompactPoints
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.SqrtDeriv

/-!
# Independence of the compact tangent test from the lifted path

Compare two real curves on the algebraic cover through one. Entrywise
first derivatives suffice because the two vacuum squares are given by
the same polynomial and the vacuum is continuous at zero.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

open Filter Topology

def SameVelocity (f g : ℝ → ℂ) : Prop :=
  f 0 = g 0 ∧ ∃ z, HasDerivAt f z 0 ∧ HasDerivAt g z 0

namespace SameVelocity
variable {f g a b : ℝ → ℂ}

theorem add (h : SameVelocity f g) (k : SameVelocity a b) :
    SameVelocity (fun t ↦ f t + a t) (fun t ↦ g t + b t) := by
  obtain ⟨e,_,hf,hg⟩ := h
  obtain ⟨d,_,ha,hb⟩ := k
  exact ⟨congrArg₂ (· + ·) e d,_,hf.add ha,hg.add hb⟩

theorem mul (h : SameVelocity f g) (k : SameVelocity a b) :
    SameVelocity (fun t ↦ f t * a t) (fun t ↦ g t * b t) := by
  obtain ⟨e,_,hf,hg⟩ := h
  obtain ⟨d,_,ha,hb⟩ := k
  exact ⟨congrArg₂ (· * ·) e d,_,hf.fun_mul ha,by simpa only [e,d] using hg.fun_mul hb⟩

theorem div (h : SameVelocity f g) (k : SameVelocity a b) (hn : a 0 ≠ 0) :
    SameVelocity (fun t ↦ f t / a t) (fun t ↦ g t / b t) := by
  obtain ⟨e,_,hf,hg⟩ := h
  obtain ⟨d,_,ha,hb⟩ := k
  exact ⟨congrArg₂ (· / ·) e d,_,hf.fun_div ha hn,by
    simpa only [e,d] using hg.fun_div hb (d ▸ hn)⟩

theorem square (h : SameVelocity (fun t ↦ f t ^ 2) (fun t ↦ g t ^ 2))
    (hf : f 0 = 1) (hg : g 0 = 1) (cf : ContinuousAt f 0) (cg : ContinuousAt g 0) :
    SameVelocity f g := by
  obtain ⟨_,z,h₁,h₂⟩ := h
  have ht (u : ℝ → ℂ) (hu : u 0 = 1) (hc : ContinuousAt u 0)
      (hd : HasDerivAt (fun t ↦ u t ^ 2) z 0) : HasDerivAt u (z • ((2:ℂ)⁻¹)) 0 := by
    have e : u =ᶠ[𝓝 0] fun t ↦ Complex.sqrt (u t ^ 2) := by
      have hp : 0 < (u 0).re := by simp [hu]
      filter_upwards [hc.re.eventually (lt_mem_nhds hp)] with t h
      exact (Complex.sq_cpow_two_inv h).symm
    have hd' := HasDerivAt.scomp (h := fun t : ℝ ↦ u t ^ 2) (0 : ℝ)
      (Complex.hasDerivAt_sqrt (z := u 0 ^ 2) (by simp [hu])) hd
    apply HasDerivAt.congr_of_eventuallyEq _ e
    simpa only [Function.comp_def,hu,one_pow,Complex.one_cpow,one_div] using hd'
  exact ⟨hf.trans hg.symm,_,ht f hf cf h₁,ht g hg cg h₂⟩

theorem polynomial {c d : ℝ → G}
    (h : ∀ u : Coordinate V, SameVelocity (fun t ↦ u (s.rep (c t)).toLinearMap)
      (fun t ↦ u (s.rep (d t)).toLinearMap)) (p : Poly V) :
    SameVelocity (fun t ↦ ev (s.rep (c t)).toLinearMap p)
      (fun t ↦ ev (s.rep (d t)).toLinearMap p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    simp only [ev,MvPolynomial.eval_C]
    exact ⟨rfl,0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | add p q ih jh => simp only [map_add]; exact ih.add jh
  | mul_X p u ih =>
    simp only [map_mul,ev,MvPolynomial.eval_X]
    exact ih.mul (h u)

end SameVelocity

theorem SheetCoefficient.same_velocity {f : G → ℂ} (hf : SheetCoefficient s f)
    (hs : ClassicalCover s) {c d : ℝ → G} (hc : c 0 = 1) (hd : d 0 = 1)
    (vc : ContinuousAt (fun t ↦ s.vacuum (c t)) 0)
    (vd : ContinuousAt (fun t ↦ s.vacuum (d t)) 0)
    (h : ∀ u : Coordinate V, SameVelocity (fun t ↦ u (s.rep (c t)).toLinearMap)
      (fun t ↦ u (s.rep (d t)).toLinearMap)) :
    SameVelocity (fun t ↦ f (c t)) (fun t ↦ f (d t)) := by
  obtain ⟨a,b,he⟩ := hf
  obtain ⟨p,hp⟩ := hs.square
  have H := SameVelocity.polynomial h
  have hv : SameVelocity (fun t ↦ s.vacuum (c t)) (fun t ↦ s.vacuum (d t)) := by
    apply SameVelocity.square _ (by rw [hc,map_one]) (by rw [hd,map_one]) vc vd
    simpa only [hp] using H p
  have e := ((H a).add (hv.mul (H b))).div hv (s.vacuum_ne _)
  simpa only [← he,mul_div_cancel_left₀ _ (s.vacuum_ne _)] using e

end BMSZ.AC
