import CombUnipotent.Theory.SiegelCharacterSelection

/-! # The normalized Siegel exponent in all six rows of (7.20) -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} (P : F.SiegelFactors)
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open RootDensity Diagonal.Forms
variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

include hs hv in
theorem ambient (F : Family A U R s xs q) (k : Cases s xs) :
    (R.sig.dim : ℝ) = s.doubled xs.sum := by
  have he : (F.S k).sig.dim = xs.sum := by
    have hd := (test_data hs.part hs.star_even hv k.property).1
    exact (congrArg (fun u : Orbit.Signs ↦ u.1 + u.2) (F.signs k)).trans hd
  rw [(F.d k).signature.dim,Nat.cast_add,(F.split hs hv k).total,F.kind,he]

include hs hv in
theorem normalized (F : Family A U R s xs q) (k : Cases s xs) :
    NativePlane.power R.sig + parameter s = (xs.sum : ℝ) / 2 := by
  have e : R.space.ε = U.space.ε :=
    (F.d k).D₀.howe.symm.ε_eq.trans (F.d k).D'.howe.symm.ε_eq.symm
  rw [NativePlane.power,ambient hs hv F k,← R.native.matched.eps,e,U.native.matched.eps]
  have hk : U.sig.kind = s.dual := (F.d k).tgt.trans (congrArg Kind.dual (F.kind k))
  cases s <;> norm_num [Kind.doubled,Analysis.Polar.Lie.sign,Analysis.Polar.Lie.diagonal,
    parameter,hk,Kind.dual] <;> ring

include hs hv in
theorem reciprocal_power (F : Family A U R s xs q) (k : Cases s xs) :
    NativePlane.power R.sig + -parameter s =
      ((xs.sum : ℝ) - 4 * parameter s) / 2 := by
  linarith [normalized hs hv F k]

include hs hv in
/-- The positivity used to construct the two characters follows from
the actual orbit descent and its supported predecessor. -/
theorem ambient_positive (F : Family A U R s xs q) (k : Cases s xs) : 0 < R.sig.dim :=
  (NativePlane.full_rank hs hv F k).2

end BMSZ.Theory.SiegelCharacter
