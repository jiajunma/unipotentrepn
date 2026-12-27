import CombUnipotent.Classical.Weights
import CombUnipotent.Analysis.IntegralTenPositive

/-! # Recovering the doubled signature from the sum on the defining spaces -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
open Symplectic.Two ActualMargins
namespace ClassicalGroup

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  {O : Oscillator (R.G × S.G) n} {j : A.G →* R.G} {ι : U.G →* R.G}

open Module LinearMap

theorem rank (S : ClassicalGroup) : finrank ℂ S.V = S.sig.dim := by
  rw [← S.space.gradingSignature_sum,S.native.matched.signature]
  rfl

theorem sum_signature (d : OrthogonalSum R.space A.space U.space)
    (ha : R.space.d = A.space.d) (hu : R.space.d = U.space.d) :
    R.sig.p = A.sig.q + U.sig.p ∧ R.sig.q = A.sig.p + U.sig.q := by
  have he : d.e.conj R.space.S = LinearMap.prodMap (-A.space.S) U.space.S := by
    apply LinearMap.ext
    intro z
    change d.e (R.space.S (d.e.symm z)) = _
    rw [d.block_S ha hu,d.e.apply_symm_apply]
    rfl
  have h₁ := congrArg (trace ℂ (A.V × U.V)) he
  rw [trace_conj',trace_prodMap',map_neg,R.space.trace_S,A.space.trace_S,U.space.trace_S,
    R.native.matched.signature,A.native.matched.signature,U.native.matched.signature] at h₁
  have h₂ := d.e.finrank_eq
  rw [finrank_prod,R.rank,A.rank,U.rank] at h₂
  simp only [Signature.dim] at h₂
  have h₃ : (R.sig.p : ℂ) + R.sig.q =
      (A.sig.p + (A.sig.q:ℂ)) + (U.sig.p + (U.sig.q:ℂ)) := by exact_mod_cast h₂
  constructor
  · suffices h : (R.sig.p : ℂ) = A.sig.q + (U.sig.p:ℂ) by exact_mod_cast h
    linear_combination (h₁ + h₃) / 2
  · suffices h : (R.sig.q : ℂ) = A.sig.p + (U.sig.q:ℂ) by exact_mod_cast h
    linear_combination (h₃ - h₁) / 2

open ActualExtension Polar.Lie

theorem compatible_kind (h : R.space.ε = A.space.ε)
    (hd : R.space.d = A.space.d) (hc : R.sig.kind = .M ↔ A.sig.kind = .M) :
    (orth R.sig ∧ orth A.sig) ∨ R.sig.kind = A.sig.kind := by
  rw [R.native.matched.eps,A.native.matched.eps] at h
  rw [R.native.matched.d,A.native.matched.d] at hd
  revert h hd hc
  cases e : R.sig.kind <;> cases f : A.sig.kind <;>
    norm_num [orth,Polar.Lie.sign,Polar.Lie.diagonal,grading,e,f]

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
