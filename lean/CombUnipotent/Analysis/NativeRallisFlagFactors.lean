import CombUnipotent.Analysis.NativeRallisFlagSection

/-! # All the factors of (7.21) on an arbitrary compatible flag -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.Family Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

variable {R : ClassicalGroup}

open Analysis.OpenCell.Induction Cutoff Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U B V : ClassicalGroup} {s : Kind} {xs ys : DualPart} {q r : Orbit.Signs}
  {F : Family A U R s xs q} {G : Family B V R s ys r}
  {i : Cases s xs} {j : Cases s ys}
  {u : F.Coordinates i} {v : G.Coordinates j}

/-- Transport the entire factor list. The large representation of
each individual character and the indexing type are unchanged. -/
def transport (P : G.SiegelFactors) (u : F.Coordinates i) (hn : 0 < R.sig.dim)
    (m : Move u P.chart) : F.SiegelFactors where
  k := i
  chart := u
  ψ := m.pull ∘ P.ψ
  natural j := m.natural (P.natural j)
  distinct := m.injective.comp P.distinct
  series := P.series
  normalized j := m.sectionOn hn (P.normalized j)

theorem transport_series (P : G.SiegelFactors) (u : F.Coordinates i) (hn : 0 < R.sig.dim)
    (m : Move u P.chart) : (transport P u hn m).series = P.series := rfl

end BMSZ.Theory.SiegelSeed
