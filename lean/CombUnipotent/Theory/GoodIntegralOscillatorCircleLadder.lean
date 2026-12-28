import CombUnipotent.Theory.GoodIntegralOscillatorCircleOrbit

/-! # The split infinitesimal action on actual determinant modes -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)

include hs hc hk hψ

theorem coefficient {x : L.X} {n : ℤ} (hx : mode B n x) (a : R.native.K) :
    HasDerivAt (fun t ↦ B.compact (L.τ (axis u hc t) x) a)
      (((n:ℂ) + 1) * SiegelRankOne.det R a ^ (n+1) +
        (1 - n) * SiegelRankOne.det R a ^ (n-1)) 0 := by
  obtain ⟨z,hz,he⟩ := square_root (SiegelFourier.unitary hc hk F a)
  obtain ⟨b,hb,hw⟩ := compact (F := F) (k := k) hs hc hk hz
  have e (t) : B.compact (L.τ (axis u hc t) x) a = value z n t := by
    refine (SiegelFourier.fibres B hs hc hk hψ _ (a := a) (c := b) ?_).trans
      (at_rotation B hs hc hk hψ hx hb hz t)
    exact he.symm.trans hw.symm
  change z ^ 2 = SiegelRankOne.det R a at he
  rw [funext e,← he]
  exact diff_aux z hz n

theorem derivative {n : ℤ} {x y w : L.X} (hx : mode B n x)
    (hy : mode B (n+1) y) (hw : mode B (n-1) w) (f : L.X →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ f (L.τ (axis u hc t) x)) (f (((n:ℂ)+1) • y + (1-(n:ℂ)) • w)) 0 := by
  obtain ⟨m⟩ := Directional.native_multiplication u
  obtain ⟨v,hv⟩ := Directional.induced_first B m hψ.continuous _ (direction (u := u) hc) x
  have e : v = ((n:ℂ)+1) • y + (1-(n:ℂ)) • w := by
    apply B.inj
    apply ContinuousMap.ext
    intro a
    rw [map_add,map_smul,map_smul,add_apply,smul_apply,
      smul_apply,smul_eq_mul,smul_eq_mul,hy,hw]
    exact (hv ((ContinuousMap.evalCLM ℂ a).comp B.compact)).unique
      (coefficient B hs hc hk hψ hx a)
  rw [← e]
  exact hv f

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
