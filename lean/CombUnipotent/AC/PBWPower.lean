import CombUnipotent.AC.PBWSymbols

/-! # From the two-sided annihilator bound to a uniform power on all symbols -/

noncomputable section
namespace BMSZ.AC.HC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable [FiniteDimensional ℂ V] {xs : DualPart}

/-- Forward half of JAMS Lemma 8.2, for every diagram. No finite
length, irreducibility or occurrence hypothesis is needed. -/
theorem power_of_bounded (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (direction Q u))
    (hm : M.bounded xs) : ∃ n, power F.Gr (sliceIdeal Q xs) n = ⊥ :=
  Symbols.power_of_support (Symbols.on_slice ha) (Symbols.of_bounded hF ha hm)

end BMSZ.AC.HC
