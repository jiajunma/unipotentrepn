import CombUnipotent.Analysis.NativeRallisDeckComplement

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep ClassicalGroup.RallisRange
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {G H N : Type} [Group G] [Group H] [Monoid N]

/-- A representation by operators descends uniquely when the kernel acts trivially. -/
theorem factor_through_matrix (p : G →* H) (hp : Function.Surjective p) (f : G →* N) (hf : ∀ g, p g = 1 → f g = 1) : ∃! r : H →* N, ∀ g, r (p g) = f g := by
  have hwell : ∀ g h : G, p g = p h → f g = f h := by
    intro g h hgh
    have hker : p (h⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hgh]
      simp
    have hg : g = h * (h⁻¹ * g) := by group
    rw [hg, map_mul, hf (h⁻¹ * g) hker, mul_one]
  choose s hs using hp
  let r : H →* N :=
    { toFun := fun y => f (s y)
      map_one' := by
        have heq : f (s 1) = f 1 := hwell (s 1) 1 (by rw [hs, map_one])
        rw [heq, map_one]
      map_mul' := by
        intro y z
        calc
          f (s (y * z)) = f (s y * s z) :=
            hwell _ _ (by simp only [map_mul, hs])
          _ = f (s y) * f (s z) := map_mul f _ _ }
  have hr : ∀ g, r (p g) = f g := by
    intro g
    change f (s (p g)) = f g
    exact hwell _ _ (by rw [hs])
  refine ⟨r, hr, ?_⟩
  intro r' hr'
  apply MonoidHom.ext
  intro y
  calc
    r' y = r' (p (s y)) := by rw [hs y]
    _ = f (s y) := hr' (s y)
    _ = r (p (s y)) := (hr (s y)).symm
    _ = r y := by rw [hs y]

end BMSZ.Theory.LeviExtension
