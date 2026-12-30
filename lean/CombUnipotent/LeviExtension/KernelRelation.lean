import CombUnipotent.LeviExtension.CovariantExpansion
import CombUnipotent.LeviExtension.CovariantModule
import CombUnipotent.LeviExtension.IdentityIdeal
import CombUnipotent.LeviExtension.LeftTranslateRegular
import CombUnipotent.LeviExtension.MeanCovariance

/-! # Descent of a vanishing relation to the split orbit -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- The mean descends the coefficients and preserves their vanishing
at the identity because the entire right subgroup lies in the zero set.
Every vector in the resulting sum is a left translate of the input. -/
theorem kernel_relation (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H) (D : H → End ℂ U)
    (hi : ∀ h, Function.Injective (D h)) {x : G → U}
    (hx : x ∈ covariantModule hE hl D) (h₁ : x 1 = 0) :
    ∃ (ι : Type) (T : Finset ι) (t : ι → G) (p : ι → orbitAlgebra s (grading hE)),
      (∀ i, p i ∈ identityIdeal (orbitAlgebra s (grading hE))) ∧
      (∀ i, (fun g ↦ x (t i * g)) ∈ covariantModule hE hl D) ∧
      x = ∑ i ∈ T, p i • (fun g ↦ x (t i * g)) := by
  obtain ⟨ι, T, t, b, hb, hz, he⟩ := covariant_expansion hs hx.1
  obtain ⟨R, hR, ha⟩ := levi_mean hE hs hc
  let p : ι → orbitAlgebra s (grading hE) := fun i ↦ ⟨_, ha _ (hb i)⟩
  let y : ι → G → U := fun i g ↦ x (t i * g)
  have hy (i : ι) : y i ∈ covariantModule hE hl D := by
    refine ⟨left_translate_regular hs _ hx.1, fun g h ↦ ?_⟩
    change x (t i * (g * h.val)) = D h (x (t i * g))
    rw [← mul_assoc, hx.2]
  refine ⟨ι, T, t, p, ?_, hy, ?_⟩
  · intro i
    change R (fun h : H ↦ b i (1 * h.val)) = 0
    have h (u : H) : x (1 * u.val) = 0 := by rw [hx.2, h₁, map_zero]
    rw [show (fun u : H ↦ b i (1 * u.val)) = fun _ ↦ 0 from
      funext fun u ↦ hz _ (h u) i, hR]
  · funext g
    rw [Finset.sum_apply]
    exact replace_coefficients R hR D hi x hx.2 T b y (fun i _ ↦ (hy i).2) he g

end BMSZ.Theory.LeviExtension.CompactBase
