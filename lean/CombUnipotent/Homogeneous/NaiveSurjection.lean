import CombUnipotent.Homogeneous.PaddedIncidence

/-! # Surjectivity in at least one of the two regular descents -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}
  {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {v : AC.KGroup (dualCover t) xs}
  {L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs}

open Stabilizer

open SYD
variable {U K : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Group K]
  {R : ClassicalSpace U} {r : Cover K R} {zs : DualPart}
  (hd : P.IsHoweDual C) (hb : Realizes P b)
  (hr : R.IsHoweDual P)
  (hG : Good b xs (finrank ℂ V)) (hp : Partition (Orbit.orthogonal b) xs)
  (hn : 2 ≤ xs.sum)
  (hz : R.gradingSignature = C.gradingSignature + eqPair (kappa b xs.sum (finrank ℂ V)))
  {a : (source C xs).points}

theorem naive_surjective (hf : f ∈ AC.incident P C i j)
    (he : finrank ℂ V = xs.tail.sum) : Function.Surjective f := by
  have hk : ker f ≤ ker (P.momentLeft C f) := ker_le_ker_comp _ _
  have hu := Submodule.finrank_mono hk
  have hm := (P.momentLeft C f).finrank_range_add_finrank_ker
  have hn := f.finrank_range_add_finrank_ker
  have he' : finrank ℂ (range (P.momentLeft C f)) = xs.tail.sum := by
    rw [hf.2.1]
    have h := (orbitRanks P xs).column _ j.prop 1
    rw [powerRank,pow_one,List.drop_one] at h
    exact h
  apply range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (range f).finrank_le (by omega)

include hG hp in
theorem either_surjective
    {l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points}
    {g : U →ₗ[ℂ] W} (hf : f ∈ AC.incident P C i j)
    (hg : g ∈ AC.incident R P j l) :
    Function.Surjective f ∨ Function.Surjective g := by
  rcases one_naive hG hp with h|h
  · exact Or.inl (naive_surjective hf h)
  have hs := ((orbitRanks P xs).column _ j.prop).size
  exact Or.inr (naive_surjective hg (hs.symm.trans h))

end BMSZ.Homogeneous
