import CombUnipotent.AC.Transfer

/-! # Two inputs to the map on stabilizer classes

The kernel quotient must preserve the exact sequences defining the source
group. Separately, the quotient must have a regular target action whose
class is independent of the joint point. Both questions include arbitrary
finite regular representations and both central characters.
-/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

abbrev At (s : Cover G Q) {ys : DualPart} (i : (orbitRanks Q ys).points) :=
  Stabilizer.groupAt s (orbitRanks Q ys) i

def diffs (s : Cover G Q) (L : Subgroup G) {U : Subgroup G}
    {X : Type} [AddCommGroup X] [Module ℂ X] (ρ : U →* Module.End ℂ X) : Submodule ℂ X :=
  Submodule.span ℂ {x | ∃ g : U, g.val ∈ L ∧ ∃ y, s.vacuum g.val • ρ g y - y = x}

omit [FiniteDimensional ℂ W] in
theorem diffs_generator (A : Generator s ys) (f : W →ₗ[ℂ] V) :
    diffs s (s.stabilizer f) A.action = relations A f := rfl

/-- The induced sequence has the prescribed maps on representatives.
Only the middle action needs the polynomial hypothesis. -/
def KernelExact (s : Cover G Q) (L : Subgroup G) (i : (orbitRanks Q ys).points) : Prop :=
  ∀ {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    (ρ : At s i →* Module.End ℂ X) (σ : At s i →* Module.End ℂ Y)
    (τ : At s i →* Module.End ℂ Z),
    Stabilizer.Polynomial (Stabilizer.groupAt s (orbitRanks Q ys))
      (Stabilizer.coordinates s) σ →
    ∀ e : Seq (S := ℂ) (Stabilizer.operators ρ) (Stabilizer.operators σ)
      (Stabilizer.operators τ),
    ∃ (j : (X ⧸ diffs s L ρ) →ₗ[ℂ] (Y ⧸ diffs s L σ))
      (q : (Y ⧸ diffs s L σ) →ₗ[ℂ] (Z ⧸ diffs s L τ)),
      Function.Injective j ∧ Function.Surjective q ∧ j.range = q.ker ∧
      (∀ x, j ((diffs s L ρ).mkQ x) = (diffs s L σ).mkQ (e.j x)) ∧
      (∀ y, q ((diffs s L σ).mkQ y) = (diffs s L τ).mkQ (e.q y))

/-- Every pair of orbit representatives determines a unique summand.
The definition of `Summand` tests every incident point and every partner. -/
def SingleValue (s : Cover G Q) (t : Cover H P) (xs : DualPart) : Prop :=
  ∀ (A : Generator s (DualPart.momentDescent xs (finrank ℂ V)))
    (j : (orbitRanks P xs).points),
    ∃! v : KGroup (dualCover t) xs, Summand A t j v

end BMSZ.AC.Joint
