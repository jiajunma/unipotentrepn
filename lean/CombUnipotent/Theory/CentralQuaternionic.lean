import CombUnipotent.Theory.CentralBranches

/-! # Obtain the first orientation in type D* from the parabolic comparison -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)] {xs : DualPart} {s : Kind}
    {z : Signs} {T : Tower} {C C' : Charts T} {h : DualOrbit xs (root s)}

namespace ParabolicInput

/-- On the quaternionic side the ambient comparison can only be
the single-sheet one. This also handles a packet outside the
signature range, where there is no parabolic family to use. -/
theorem quaternionic (m : ParabolicInput D C h z) (hs : s = .Dstar) :
    Connected D (C.Unip xs s z) xs s z .I := by
  subst s
  by_cases fit : Fits xs .Dstar z
  · by_cases hp : OrbitInput xs (root .Dstar)
    · simpa [Full,twists] using m.pure fit hp
    obtain ⟨L,b,_,k⟩ := m.mixed fit hp
    cases k with
    | single _ hc => exact hc
    | double ht => simp [twists] at ht
    | oriented ht => simp [TwoOrbits] at ht
  · simpa [Whole,TwoOrbits,Full,twists] using m.outside fit

/-- The counting identification in the first orientation is already
present in the comparison. Only the second one has to be supplied. -/
theorem orientations (m : ParabolicInput D C h z) (he : Exceptional xs s)
    (o : Connected D (C'.Unip xs s z) xs s z .II) :
    OrientedPair D C C' xs s z := ⟨he,m.quaternionic he.1,o⟩

end ParabolicInput

end BMSZ.Theory
