import CombUnipotent.Homogeneous.EffectiveQuotient

/-! # The second kernel and the identity partner in Lemma 10.4 -/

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

variable {U K : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Group K]
  {R : ClassicalSpace U} {r : Cover K R}
  {zs : DualPart} {l : (orbitRanks R zs).points} {g : U →ₗ[ℂ] W}
  (hd : P.IsHoweDual C)
  (hf : f ∈ AC.incident P C i j) (hg : g ∈ AC.incident R P j l)
  (ho : Function.Surjective f ∨ Function.Surjective g)

include hf hg in
theorem incident_moment : P.momentLeft C f = R.momentRight P g :=
  hf.2.1.trans hg.2.2.symm

include hf hg in
theorem kernel_adjoint (h : Function.Surjective f) {k : H}
    (hk : k ∈ (dualCover t).stabilizer g) (x : V) :
    t.rep k (P.bilAdjoint C f x) = P.bilAdjoint C f x := by
  obtain ⟨y,rfl⟩ := h x
  change t.rep k (P.momentLeft C f y) = P.momentLeft C f y
  rw [incident_moment hf hg]
  exact hk _

include hd hf hg ho in
theorem kernel_partner (s : Cover G C) {k : H} (hk : k ∈ (dualCover t).stabilizer g) :
    s.Matches t f 1 k := by
  intro y
  rw [map_one]
  change f y = f (t.rep k y)
  rcases ho with h|h
  · apply C.form_ext_right
    intro x
    have he := (t.compact k).1 (P.bilAdjoint C f x) y
    rw [kernel_adjoint hf hg h hk,P.bilAdjoint_spec_left C hd,
      P.bilAdjoint_spec_left C hd] at he
    exact (neg_injective he).symm
  obtain ⟨u,rfl⟩ := h y
  exact congrArg f (hk u).symm

end BMSZ.Homogeneous
