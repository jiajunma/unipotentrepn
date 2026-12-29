import CombUnipotent.Analysis.NativeRallisSpectrumRatio

/-! # Derivatives of both actions on the common compact realization -/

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

variable (hs : Setup s xs q) (hc : s = .Cstar) (hr : xs.sum = 2*n)
    (hψ : u.frame.native.Natural ψ)
    (e : Y.X ≃L[ℂ] Z.X) (he : ∀ x, B.compact (e x) = S.compact x)


def side (e : Y.X ≃L[ℂ] Z.X) (r : Bool) (g : R.G) : Y.X →L[ℂ] Y.X :=
  if r then e.symm.toContinuousLinearMap.comp ((Z.τ g).comp e.toContinuousLinearMap)
  else Y.τ g

def Switch (e : Y.X ≃L[ℂ] Z.X) (r : Bool) (T : Y.X →L[ℂ] Y.X) : Prop :=
  ∀ g x, T (side e r g x) = side e (!r) g (T x)

def Tangent (e : Y.X ≃L[ℂ] Z.X) (r : Bool) (d : ℝ → R.G) (x w : Y.X) : Prop :=
  ∀ L : Y.X →L[ℂ] ℂ, HasDerivAt (fun t ↦ L (side e r (d t) x)) (L w) 0

include S B hψ in
theorem tangent (r : Bool) {d : ℝ → R.G} (hd : Direction d) (x : Y.X) :
    ∃ w, Tangent e r d x w := by
  obtain ⟨m⟩ := Directional.native_multiplication u
  cases r
  · exact Directional.induced_first S m hψ.continuous d hd x
  obtain ⟨w,hw⟩ := Directional.induced_first B m (hψ.continuous.comp continuous_inv) d hd (e x)
  exact ⟨e.symm w,fun L ↦ hw (L.comp e.symm.toContinuousLinearMap)⟩

include S in
theorem map_tangent {r : Bool} {T : Y.X →L[ℂ] Y.X} (hT : Switch e r T)
    {d : ℝ → R.G} {x v w : Y.X}
    (hv : Tangent e r d x v) (hw : Tangent e (!r) d x w)
    {z : ℂ} (hz : T x = z • x) : T v = z • w := by
  apply S.inj
  ext1 a
  let L := (ContinuousMap.evalCLM ℂ a).comp S.compact
  have he' : L (T v) = z * L w := by
    have h : HasDerivAt (fun t ↦ L (T (side e r (d t) x))) (L (T v)) 0 := hv (L.comp T)
    unfold Switch at hT
    simp only [hT,hz,map_smul,smul_eq_mul] at h
    exact h.unique ((hw L).const_mul z)
  change L (T v) = L (z • w)
  rw [he',map_smul,smul_eq_mul]

def extra (r : Bool) (c z : ℂ) : ℂ :=
  if r then ((-2 * (c * z)).re:ℂ) else 0

include hs hc hr hψ he in
theorem correction {i : Fin n} {c : ℂ} (g : D.Arc i c) (r : Bool) {v w : Y.X}
    (hw : Tangent e r g.path v w) {z : ℂ} {x : R.native.K}
    (h : HasDerivAt (fun t ↦ S.compact (Y.τ (g.path t) v) x) z 0) :
    S.compact w x = z + extra r c (D.Z x (Skew.diagonal i)) * S.compact v x := by
  have ht := hw ((ContinuousMap.evalCLM ℂ x).comp S.compact)
  change HasDerivAt (fun t ↦ S.compact (side e r (g.path t) v) x) (S.compact w x) 0 at ht
  cases r
  · simpa only [extra,Bool.false_eq_true,ite_false,zero_mul,add_zero] using ht.unique h
  obtain ⟨d,y,h₀,hd,_,_,_,ha⟩ := g.moves x
  have hb (t) : S.compact (side e true (g.path t) v) x =
      (‖d t‖:ℂ) * S.compact (Y.τ (g.path t) v) x := by
    change S.compact (e.symm (Z.τ _ (e v))) x = _
    rw [← he,e.apply_symm_apply]
    exact reciprocal_move S B hs hc hr hψ (Fin.pos i) e he (ha t) v
  simp_rw [hb] at ht
  have hh := ht.unique ((norm_at_one hd h₀).mul h)
  have hx : Y.τ (g.path 0) v = v := by rw [g.direction.zero,map_one]; rfl
  simpa only [extra,ite_true,h₀,hx,norm_one,
    Complex.ofReal_one,one_mul,add_comm] using hh
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
