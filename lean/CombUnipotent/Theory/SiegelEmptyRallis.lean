import CombUnipotent.Theory.SiegelEmptyDiagram

/-! # The rank-one residual sequence from Harish-Chandra models alone -/

noncomputable section

namespace BMSZ.Theory.SiegelEmpty
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.Symplectic.Two.Inactive ClassicalSpace RootDensity
open ClassicalGroup.Family

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  (F : ClassicalGroup.Family A U R s xs q) (hc : s = .Cstar)
  (i : Cases s xs)
variable (hk : xs.sum = 2)

include hc hk
theorem exists_residue : Nonempty (F.Residue (Lower xs)) := by
  obtain ⟨Z⟩ := exists_source
  obtain ⟨j,_⟩ := (SiegelRankOne.bijective hc hk).2 true
  exact ⟨residue F hc hk j Z⟩

variable (hs : Setup s xs q)
include hs F

theorem source_dim : A.sig.dim = 0 := by
  obtain ⟨Z⟩ := exists_residue F hc hk
  have := SiegelCharacter.endpoint hk
  obtain ⟨j,_⟩ := (SiegelRankOne.bijective hc hk).2 true
  exact SiegelVacuum.source_dim Z hs j hc default hk

theorem source_trivial : Subsingleton A.G := by
  obtain ⟨Z⟩ := exists_residue F hc hk
  have := SiegelCharacter.endpoint hk
  obtain ⟨j,_⟩ := (SiegelRankOne.bijective hc hk).2 true
  exact SiegelVacuum.source_trivial Z hs j hc default hk

omit hc hk hs F in
theorem rallis {P : SiegelProblem} (H : SiegelRankOne.Data P) (h : P.s = .Cstar)
    (hn : P.xs.sum = 2) : P.Rallis :=
  (SiegelCircle.iff_residue H h hn).mpr (exists_residue P.family h hn)

end BMSZ.Theory.SiegelEmpty
