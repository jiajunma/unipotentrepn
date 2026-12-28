import CombUnipotent.Theory.SiegelFourierSections

/-! # Every compact matrix coefficient factors through the grading determinant -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
open MeasureTheory Diagonal.Forms Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R} (B : ScalarSection u ψ L)
variable (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)

include B hs hc hk hψ

theorem fibres (x : L.X) {a c : R.native.K}
    (h : character hc hk F a = character hc hk F c) : B.compact x a = B.compact x c := by
  let χ := character hc hk F
  have hd : χ (a*c⁻¹) = 1 := by
    rw [map_mul,show χ a = χ c from h,← map_mul,mul_inv_cancel,map_one]
  let b : u.frame.native.large.comap R.native.K.subtype :=
    ⟨a*c⁻¹,(kernel u.frame.native hs hc hk (a*c⁻¹)).mpr hd⟩
  have he := ((B.full (B.compact x)).mp (Set.mem_range_self x)).2 b c
  rw [inducing hc hψ,one_mul] at he
  rwa [show b.val * c = a from inv_mul_cancel_right _ _] at he

theorem factors (x : L.X) {a c : R.native.K}
    (h : character hc hk F a = character hc hk F c) :
    L.τ (R.native.K.subtype a) x = L.τ (R.native.K.subtype c) x := by
  apply B.inj
  apply ContinuousMap.ext
  intro b
  rw [translate,translate]
  exact fibres B hs hc hk hψ x (by rw [map_mul,map_mul,h])

end BMSZ.Theory.SiegelFourier
