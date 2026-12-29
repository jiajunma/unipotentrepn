import CombUnipotent.Homogeneous.DoubleRankApplied
import CombUnipotent.Analysis.IntegralCycleTwistLayers

/-! # Character twists and the weak cycle of an effective class -/

namespace BMSZ.Homogeneous
open BMSZ BMSZ.Homogeneous Module LinearMap BMSZ.Cayley.KS
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit BMSZ.Orbit OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD BMSZ.AC.Bundles OrbitFibre Characters

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {s : Cover G C} {ys : DualPart}
    {X : Type} [AddCommGroup X] [Module (BMSZ.Analysis.SectionTen.Moment.Poly V) X]
    [Module ℂ X] [IsScalarTower ℂ (BMSZ.Analysis.SectionTen.Moment.Poly V) X]

theorem symbol_valid_character {K' : Type*} {ρ : K' → G} {w : K' → X →+ X}
    (hv : Cycle.Valid s ρ ys w) (p q : ℕ) :
    Cycle.Valid s ρ ys (Characters.scale (fun k ↦ character s p q (ρ k)) w) := by
  obtain ⟨hM, hm, v, rfl, d, ha⟩ := valid_iff.mp hv
  exact valid_iff.mpr ⟨hM, hm, _, rfl, _, Cycle.algebraic ha p q⟩

theorem fibre_character {v : G → X →+ X} (d : Compatible s v) (χ : G →* ℂ)
    (i : (orbitRanks C ys).points) (g : groupAt s (orbitRanks C ys) i)
    (z : Fibre X ((orbitRanks C ys).matrix i)) :
    Stabilizer.representation (multiplied d χ) i g z =
      χ g.val • Stabilizer.representation d i g z := by
  let I := multiple X (BMSZ.Analysis.SectionTen.Moment.point ((orbitRanks C ys).matrix i)).asIdeal
  obtain ⟨x, rfl⟩ := I.mkQ_surjective z
  change I.mkQ (χ g.val • v g.val x) = χ g.val • I.mkQ (v g.val x)
  rw [map_smul_of_tower]

theorem reduced_action_eq (J : Indexed s (orbitRanks C ys)) {v w : G → X →+ X}
    (e : v = w) (d : Compatible s v) (f : Compatible s w) :
    (Stabilizer.reduced J).value d = (Stabilizer.reduced J).value f := by
  subst w
  rfl

theorem fullWeak_determinant (hs : AC.ClassicalCover s) (x : GroupOf s ys) :
    fullWeak s ys (determinantClass hs ys x) = fullWeak s ys x := by
  rw [fullWeak_expansion hs (determinantClass hs ys x), fullWeak_expansion hs x]
  apply Finset.sum_congr rfl
  intro i _
  rw [determinantClass_rank hs i x]

theorem integral_class_zero {x : AC.KGroup s ys} (hx : 0 ≤ x)
    (h : Stabilizer.weak s (orbitRanks C ys) x = 0) :
    x = 0 := by
  have h' := Stabilizer.reflect (s := s) (O := orbitRanks C ys)
    (r := ({()} : Finset Unit))
    (X := fun _ : Unit => (0 : AC.KGroup s ys))
    (Y := fun _ : Unit => x)
    (by
      intro i _
      exact hx)
    (by simp [h])
  exact (h' () (Finset.mem_singleton_self ())).symm

end BMSZ.Homogeneous
