import CombUnipotent.Analysis.NativeRallisSpectrumCoefficient

/-! # The exact eigenvalue recurrence for consecutive integral labels -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {Z : Sections R} (B : ScalarSection u (reciprocal ψ) Z)
  {n : ℕ} (D : Tube.Picture S n)

open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open Fischer.Motion Fischer.Variation
open Complex (I)


def Recurs (r : Bool) (l : (Fin n → ℤ) → ℂ) : Prop :=
  ∀ {x y : Fin n → ℤ} {i : Fin n}, Adjacent x y i →
    l y * stepWeight r x i = l x * stepWeight (!r) x i

variable (C : D.Types) (c : Types Y → ℂ)

def atLabel (x : Fin n → ℤ) : ℂ :=
  if h : Antitone x then c ⟨C.label x,C.simple _ h⟩ else 0

theorem atLabel_eq {x : Fin n → ℤ} (h : Antitone x) :
    atLabel S D C c x = c ⟨C.label x,C.simple _ h⟩ := dite_eq_left h

variable (hs : Setup s xs q) (hc : s = .Cstar) (hr : xs.sum = 2*n)
    (hψ : u.frame.native.Natural ψ)
    (e : Y.X ≃L[ℂ] Z.X) (he : ∀ x, B.compact (e x) = S.compact x)


include C hs hc hr hψ he in
theorem recurrence (hg : D.Arcs) (hR : D.Rows) (hm : CW.ModuleOf R Y.τ)
    {r : Bool} {T : Y.X →L[ℂ] Y.X} (hT : Switch e r T)
    (ht : Commutes Y T.toLinearMap) (htc : Acts T c) :
    Recurs r (atLabel S D C c) := by
  intro x y i h
  obtain ⟨a,p,w,hp,hw,hn⟩ := h.pair
  have hY := C.simple _ h.high
  have := hY.finite
  let W := (project S (C.label y)).ker
  have hk : SiegelBarrier.Stable Y W := ker_stable S hY.stable
  have hz {z : Fin n → ℤ} (hz : Antitone z) :
      ∀ v ∈ C.label z, T v = atLabel S D C c z • v := by
    rw [atLabel_eq _ _ _ _ hz]
    exact htc ⟨C.label z,C.simple _ hz⟩
  have hv := transport S B D hs hc hr hψ e he hg hT i a p hp.skew
    (hz h.low _ (C.vector false x h.low a p hp).1)
  refine edge_detect h hp hw hn (W.comap (D.embed false a)) (hR false a W hk) ?_ r _ _ ?_
  · intro h0
    have h0' : project S (C.label y) (D.embed false a w) = 0 := h0
    have hw' := C.vector false y h.high a w hw
    exact hw'.2 ((project_id S (V := C.label y) hw'.1).symm.trans h0')
  change component S hY (D.embed false a _) = 0
  rw [map_sub,map_smul,map_smul,← hv,map_sub,map_smul,
    diagonal S hY (countable S C) hm T ht (hz h.high),sub_self]
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
