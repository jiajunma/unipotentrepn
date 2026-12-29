import CombUnipotent.Homogeneous.Orbits
import CombUnipotent.AC.Transfer

/-! # The full stabilizer group in the associated cycle calculation -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}


variable [FiniteDimensional ℂ V] (s : Cover G C) (xs : DualPart)

abbrev presentation : Fibres (orbitRanks C xs).points :=
  descent (Stabilizer.groupAt s (orbitRanks C xs)) (Stabilizer.coordinates s)

/-- The integral classes used for positivity in §8. -/
def classicalEquiv : (presentation s xs).K ≃+o AC.KGroup s xs :=
  orderedEquiv _ _

theorem classical_bundle (A : Datum (Stabilizer.groupAt s (orbitRanks C xs))
    (Stabilizer.coordinates s)) :
    classicalEquiv s xs ((presentation s xs).bundle A) =
      (Stabilizer.full s (orbitRanks C xs)).bundle A.fibre := ordered_bundle _ _ _

theorem classical_rank (x : (presentation s xs).K) :
    (Stabilizer.full s (orbitRanks C xs)).weak (classicalEquiv s xs x) =
      (presentation s xs).weak x := weak _ _ _

theorem classical_order (x y : (presentation s xs).K) :
    classicalEquiv s xs x ≤ classicalEquiv s xs y ↔ x ≤ y := map_le_map_iff _

theorem classical_actual (x : Classes (presentation s xs)) :
    complexEquiv (Stabilizer.groupAt s (orbitRanks C xs)) (Stabilizer.coordinates s) x ∈
        actual (Stabilizer.full s (orbitRanks C xs)) ↔ x ∈ actual (presentation s xs) :=
  actual_iff _ _ _

variable {s xs}

omit [FiniteDimensional ℂ V] in
theorem kernel_central (hs : AC.ClassicalCover s) {k : G} (hk : k ∈ s.rep.ker) (g : G) :
    k*g = g*k := by
  apply hs.faithful
  exact Prod.ext (by simp [MonoidHom.mem_ker.mp hk]) (by simp [mul_comm])

/-- The scalar action of a kernel element on all fibres is equivalent to
its scalar action at the base point. Descent retains the covering character. -/
theorem kernel_character (hs : AC.ClassicalCover s) (A : Datum (Stabilizer.groupAt s (orbitRanks C xs))
    (Stabilizer.coordinates s)) {k : G} (hk : k ∈ s.rep.ker) (c : ℂ) :
    let u : Stabilizer.groupAt s (orbitRanks C xs) A.base := ⟨k,kernel_le s _ _ hk⟩
    (∀ x, A.fibre.action u x = c • x) ↔
      ∀ g x, A.glue g u (A.move g (k*g) x) = c • x := by
  intro u
  constructor
  · intro h g x
    obtain ⟨y,rfl⟩ := (A.transport 1 g).surjective x
    rw [kernel_central hs hk]
    change A.glue g u (A.move g (g*u.val) (A.move 1 g y)) = c • A.move 1 g y
    rw [A.move_comp,A.gauge,show A.act u y = c • y from h y,map_smul]
  · intro h x
    have he := h 1 x
    rw [mul_one] at he
    exact he

end BMSZ.Homogeneous
