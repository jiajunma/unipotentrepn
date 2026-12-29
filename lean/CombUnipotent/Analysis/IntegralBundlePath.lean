import CombUnipotent.Analysis.IntegralBundleVacuum

/-!
# Matching two actual moment fibres in Proposition 10.5

Keep the three signed orbit labels as indices. The input operator is fixed
across intermediate signatures. Neither a marking character on its fibre
nor a numerical equality of dimensions is part of the path data.
-/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Bundle
open Module LinearMap BMSZ.Orbit
open BMSZ.Analysis BMSZ.Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Polarized Characters

variable {W G : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [Group G] {D : ClassicalSpace W} {s : Cover G D}
  {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}
  {y : Module.End ℂ W} {E F J : SYD} {xs : DualPart} {k : Kind}

/-- Only the absolute row dimensions are specified. The witness in
Fits records the Jordan rows, with no action on the fibre. -/
def Reads (D : ClassicalSpace W) (y : Module.End ℂ W) (E : SYD) : Prop :=
  ∃ X : ILS, Fits D y X ∧ X.unmark = E

/-- The second moment is based at the same operator as the first output. -/
structure Path (s : Cover G D) (xs : DualPart) (y : Module.End ℂ W) (E F J : SYD) where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  [finV : FiniteDimensional ℂ V]
  Z : Type
  [addZ : AddCommGroup Z]
  [modZ : Module ℂ Z]
  [finZ : FiniteDimensional ℂ Z]
  H : Type
  [groupH : Group H]
  K : Type
  [groupK : Group K]
  C : ClassicalSpace V
  P : ClassicalSpace Z
  t : Cover H C
  b : Cover K P
  f : V →ₗ[ℂ] W
  g : Z →ₗ[ℂ] V
  ys : DualPart
  first : Incident C D xs f
  second : Incident P C ys g
  input : C.momentRight D f = y
  same : C.momentLeft D f = P.momentRight C g
  sourceRows : Reads D y E
  middleRows : Reads C (C.momentLeft D f) F
  finalRows : Reads P (P.momentLeft C g) J

attribute [instance] Path.addV Path.modV Path.finV Path.addZ Path.modZ Path.finZ
  Path.groupH Path.groupK

namespace Path
variable (p : Path s xs y E F J)

omit [FiniteDimensional ℂ W] in
/-- The source is unchanged across the possible cuts. -/
theorem kernel_agreement :
    ker (p.C.momentLeft D p.f) = ker (p.P.momentRight p.C p.g) :=
  congrArg LinearMap.ker p.same

/-- Rank in the case where the return has a one-dimensional complement. -/
def orthogonalRank (d : Polarized.Compatible s u) (hv : ∀ i, p.t.vacuum i = 1) :=
  finrank ℂ (Output d p.t p.f ⧸
    moving (returning p.b d p.first.kernel p.kernel_agreement hv))

theorem orthogonalRank_eq (hn : finrank ℂ W = xs.tail.sum)
    (hi : Descended d p.t p.f) (hv : ∀ i, p.t.vacuum i = 1) :
    p.orthogonalRank d hv = finrank ℂ (Fibre M y) := by
  have hz : finrank ℂ (ker (p.C.bilAdjoint D p.f)) = 0 := by
    rw [p.first.defect,hn,Nat.sub_self]
  exact (return_rank p.b p.first.kernel p.kernel_agreement hv hz hi).trans
    (congrArg (fun x ↦ finrank ℂ (Fibre M x)) p.input)

end Path

/-- The target and source normalizations of the intermediate group
have a common defining action and inverse kernel characters. -/
structure NaivePath (s : Cover G D) (xs : DualPart) (y : Module.End ℂ W) (E F J : SYD)
    extends Path s xs y E F J where
  next : Cover H C
  pair : KernelPair t next
  naive : finrank ℂ V = ys.tail.sum

namespace NaivePath
variable (p : NaivePath s xs y E F J)

/-- Dimension of the actual second quotient of the first output. -/
def rank (d : Polarized.Compatible s u) :=
  finrank ℂ (Output d p.t p.f ⧸
    moving (p.pair.returnAction p.second p.naive d p.f))

omit [FiniteDimensional ℂ W] in
theorem first_rank (d : Polarized.Compatible s u) :
    p.rank d = finrank ℂ (Output d p.t p.f) :=
  p.pair.return_rank p.second p.naive d p.f

theorem both_naive (hn : finrank ℂ W = xs.tail.sum)
    (hi : Descended d p.t p.f) : p.rank d = finrank ℂ (Fibre M y) :=
  (p.first_rank d).trans ((p.first.naive_rank hn hi).trans
    (congrArg (fun x ↦ finrank ℂ (Fibre M x)) p.input))

theorem determinant_pair [Module.Finite (Poly W) M]
    (hg : Good k xs (finrank ℂ W)) (hn : finrank ℂ W ≠ xs.tail.sum)
    (hi : Descended d p.t p.f) :
    p.rank d + p.rank (Cycle.multiplied d (character s 1 1)) =
      finrank ℂ (Fibre M y) := by
  rw [first_rank, first_rank]
  exact (p.first.boundary_rank hg hn hi).trans
    (congrArg (fun x ↦ finrank ℂ (Fibre M x)) p.input)

end NaivePath

end BMSZ.ClassicalSpace.PolarOrbit.Bundle
