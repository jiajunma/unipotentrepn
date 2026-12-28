import CombUnipotent.Theory.SiegelLiftSquare

/-! # Identifying the two genuine factors in a fixed Siegel family -/

noncomputable section

namespace BMSZ.Theory.SiegelLift
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open BMSZ.Theory.SiegelCharacter Analysis.Symplectic
open Analysis.Symplectic.Two Analysis.Symplectic.Two.Inactive ClassicalSpace
open Analysis.Polar.Conjugacy

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} (P : F.SiegelFactors)
open Diagonal.Forms

include P in
theorem rank_pos (hs : s = .B ∨ s = .D) : 0 < R.sig.dim := by
  let p := P.chart.frame.native
  obtain ⟨t,ht⟩ := sign_exists P hs
  by_contra! h
  have hh : Module.finrank ℂ p.X = 0 := by have := p.dim_X; omega
  have : Subsingleton p.X := Module.finrank_zero_iff.mp hh
  have hf : p.paper.complexBlock (p.siegel.A t) = 1 :=
    LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  have hd : p.siegel.complexDet p.paper t = 1 := by
    change (p.paper.complexBlock (p.siegel.A t)).det = _
    rw [hf,map_one]
  have hv := orientation_det p.siegel p.paper (d := 1) (hd.trans Complex.ofReal_one.symm)
  change orientation p.siegel p.paper t = -1 at ht
  rw [ht] at hv
  norm_num at hv

theorem type_B (hs : s = .B) {i j : Characters s} (h : i ≠ j) :
    P.ψ j = reciprocal (P.ψ i) := by
  rw [other P (.inl hs) h,reciprocal_sign _ hs (rank_pos P (.inl hs)) (P.natural i)]

theorem odd_signs (hs : s = .B) {i j : Characters s} (h : i ≠ j)
    {t : P.chart.frame.native.large} (ht : sign P.chart.frame.native t = -1) :
    (P.ψ i t = Complex.I ∧ P.ψ j t = -Complex.I) ∨
    (P.ψ i t = -Complex.I ∧ P.ψ j t = Complex.I) := by
  rw [other P (.inl hs) h,MonoidHom.mul_apply,ht,mul_neg_one]
  rcases negative_values _ hs (rank_pos P (.inl hs)) (P.natural i) ht with he | he <;>
    simp [he]

theorem self_dual (hs : s = .D) (i : Characters s) : P.ψ i = reciprocal (P.ψ i) := by
  apply MonoidHom.ext
  intro t
  rw [reciprocal_apply]
  apply eq_inv_of_mul_eq_one_left
  rw [← sq]
  subst s
  exact (P.natural i).power t

end BMSZ.Theory.SiegelLift
