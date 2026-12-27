import CombUnipotent.Analysis.OpenCellCompactWalRadical

/-! # The numerical exponent of the Siegel modulus -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

theorem signs : p.datum.sign * sign U = (Polar.Lie.sign R.sig).re := by
  have e : R.space.ε = U.space.ε :=
    (F.d k).D₀.howe.symm.ε_eq.trans (F.d k).D'.howe.symm.ε_eq.symm
  rw [← R.native.matched.eps,e]
  change U.space.d.re * (U.space.ε * U.space.d).re = _
  rcases U.space.d_cases with h|h <;> simp [h]

def power (o : Signature) : ℝ := (o.dim - 2 * (Polar.Lie.sign o).re) / 4

theorem exponent (hn : 0 < R.sig.dim) : p.datum.exponent = power R.sig := by
  have hm : (R.sig.dim : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Siegel.Datum.exponent,p.rad_rank,p.dim_plane,power,
    ← p.signs]
  field_simp
  ring

theorem exponent_nu (o : Signature) :
    power o - o.kind.nu o.dim/2 = o.kind.alpha - o.dim/4 := by
  unfold power
  cases h : o.kind <;>
    norm_num [Kind.nu,Kind.alpha,Kind.mult,Polar.Lie.sign,Polar.Lie.diagonal,h] <;> ring

variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
include hs hv in
theorem full_rank (F : Family A U R s xs q) (k : Cases s xs) :
    2*R.sig.copies*R.sig.rank = R.sig.dim ∧ 0 < R.sig.dim := by
  have he := (F.d k).signature
  have h := F.split hs hv k
  have e : R.sig.p = R.sig.q := by rw [he.left,he.right,h.left,h.right]; omega
  have hp : R.sig.p = ActualMargins.half (F.S k).sig := by
    rw [he.left,h.left,← h.ambient,Signature.dim]
    omega
  have hpos : 0 < R.sig.dim := by
    have := h.size
    rw [Signature.dim,hp,ActualMargins.half]
    cases (F.S k).sig.kind <;> simp only <;> omega
  refine ⟨?_,hpos⟩
  have hstar : R.sig.kind = .Dstar → R.sig.p % 2 = 0 := by
    intro ht
    have hk : A.sig.kind = .Dstar := by
      rcases he.kinds with ⟨h',_,_⟩|⟨hh,_⟩
      · rcases h' with h'|h' <;> simp [ht] at h'
      · exact hh.symm.trans ht
    have hh : (F.S k).sig.kind = .Cstar := by
      rw [h.src] at hk
      cases hi : (F.S k).sig.kind <;> simp [hi,Kind.dual] at hk ⊢
    have hv' := (F.S k).sig.valid
    rw [hh] at hv'
    simp only [RootDensity.Valid] at hv'
    simp only [hp,ActualMargins.half,hh,Signature.dim]
    omega
  have hr := R.sig.valid
  cases h₀ : R.sig.kind <;>
    simp [Signature.copies,Signature.rank,Signature.dim,h₀,RootDensity.Valid] at hr hstar ⊢ <;>
    omega

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
