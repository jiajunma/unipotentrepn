import CombUnipotent.Theory.WavefrontPatchRestrict

/-! # Target test integrals in the product coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable {hp : Isotropic C P} {A : Set (Submodule ℂ V)} {c : ℝ≥0}
  {u : RealClasses hp.adapted.space ys} {v : RealClasses C (induceComplex s (finrank ℂ P) ys)}
  {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
  (W : PatchWindow hp N (RealClasses.ofMatrix hN hn) v A c)
  (U : realRadical C P ≃L[ℝ] realRadical C P)
  (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y)
  (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
  (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P) [NeZero c]

def PatchWindow.volumeIntegral (a : ℝ≥0) (q : Chart V → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p in W.rectangle, q (W.point p) * ENNReal.ofReal (W.weight a p) ∂W.basis.addHaar

include hs hk hd hb hU

theorem PatchWindow.target_volume
    {D : Orbital C (induceComplex s (finrank ℂ P) ys)}
    (hD : LiouvilleRule v (D.μ v)) {q : Chart V → ℝ≥0∞}
    (hq : Measurable q) (ht : Function.support q ⊆ W.target) :
    (∫⁻ x, q x ∂D.μ v) = W.volumeIntegral (radicalScale U c) q := by
  rw [W.target_cut (D := D) ht,W.target_integral U hU hs hk hd hb hD q hq,
    W.parameter_cut _ ht]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
