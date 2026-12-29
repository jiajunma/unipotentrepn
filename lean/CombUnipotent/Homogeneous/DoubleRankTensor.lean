import CombUnipotent.Homogeneous.DoubleRankCharacter

/-! # The full stabilizer action of the translated source -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

open OrbitFibre

variable [FiniteDimensional ℂ V]
  {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly V) X] [Module ℂ X]
  [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly V) X]
  {v : G → X →+ X} {d : Compatible s v}
  {K' : Type*} {ρ : K' → G} {w : K' → X →+ X}

open Characters

theorem entry_action_eq {i : (orbitRanks C ys).points} {n : ℕ}
    {a c : groupAt s (orbitRanks C ys) i →* Module.End ℂ (Fin n → ℂ)}
    {ha : Stabilizer.Polynomial (groupAt s (orbitRanks C ys)) (coordinates s) a}
    {hc : Stabilizer.Polynomial (groupAt s (orbitRanks C ys)) (coordinates s) c}
    (h : a = c) : (⟨i,n,a,ha⟩ : AC.Generator s ys) = ⟨i,n,c,hc⟩ := by
  subst c
  rfl

theorem fibre_entry_determinant [Module.Finite (Analysis.SectionTen.Moment.Poly V) X]
    (ha : d.Algebraic) (i : (orbitRanks C ys).points) :
    let _ := finite_fibre X ((orbitRanks C ys).matrix i)
    Stabilizer.entry (Stabilizer.regular (Cycle.algebraic ha 1 1) i) =
      determinantEntry (Stabilizer.entry (Stabilizer.regular ha i)) := by
  have := finite_fibre X ((orbitRanks C ys).matrix i)
  apply entry_action_eq
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro z
  let e := Stabilizer.coords (Fibre X ((orbitRanks C ys).matrix i))
  change e (Stabilizer.representation (multiplied d (character s 1 1)) i g (e.symm z)) =
    character s 1 1 g.val • e (Stabilizer.representation d i g (e.symm z))
  rw [fibre_character,map_smul]

theorem determinant_term [Module.Finite (Analysis.SectionTen.Moment.Poly V) X]
    (ha : d.Algebraic) (i : (orbitRanks C ys).points) :
    Stabilizer.term (multiplied d (character s 1 1)) i =
      (determinantAssignment s ys).onK (Stabilizer.term d i) := by
  have := finite_fibre X ((orbitRanks C ys).matrix i)
  rw [Stabilizer.term_eq (Cycle.algebraic ha 1 1),Stabilizer.term_eq ha]
  unfold Stabilizer.ofAction
  rw [fibre_entry_determinant ha i]
  exact ((determinantAssignment s ys).on_bundle _).symm

theorem determinant_reduced [Module.Finite (Analysis.SectionTen.Moment.Poly V) X]
    (J : Indexed s (orbitRanks C ys)) (ha : d.Algebraic) :
    (Stabilizer.reduced J).value (multiplied d (character s 1 1)) =
      (determinantAssignment s ys).onK ((Stabilizer.reduced J).value d) := by
  change (∑ i : (orbitRanks C ys).points, Stabilizer.term _ i) =
    (determinantAssignment s ys).onK (∑ i : (orbitRanks C ys).points, Stabilizer.term d i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ determinant_term ha i

end BMSZ.Homogeneous
