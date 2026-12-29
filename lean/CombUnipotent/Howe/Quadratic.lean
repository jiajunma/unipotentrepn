import CombUnipotent.Howe.Surjective
import CombUnipotent.Howe.Radial

/-!
# Generation of compact invariants by quadratics

Let a real Euclidean parameter space act real-linearly by complex
endomorphisms. The hypotheses concern the matrices, their polar factors
and the isometries implementing right multiplication. They make no
assumption about the polynomial invariants. The conclusion holds in
every degree, including the constants in degree zero.
-/

noncomputable section
namespace BMSZ.Howe.Fischer
open MeasureTheory Module Radial
open scoped InnerProductSpace

variable {A E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (X : A →ₗ[ℝ] End ℂ E) {G : Set (End ℂ E)}

def Rotations (X : A →ₗ[ℝ] End ℂ E) (G : Set (End ℂ E)) : Prop :=
  ∀ g ∈ G, ∃ u : A ≃ₗᵢ[ℝ] A, ∀ x z, X (u x) z = X x (g z)

def point (z : E) : A →ₗ[ℝ] E where
  toFun x := X x z
  map_add' x y := by rw [map_add, LinearMap.add_apply]
  map_smul' t x := by rw [map_smul, LinearMap.smul_apply]; rfl

def matrixForm (v z : E) : A →ₗ[ℝ] ℂ :=
  ((InnerProductSpace.toDualMap ℂ E v).toLinearMap.restrictScalars ℝ).comp (point X z)

variable (rot : Rotations X G) (pol : Dense (polarLocus X G))
  {u : A} (unit : X u = 1)

section Volume
variable [MeasurableSpace A] [BorelSpace A] (r : ℝ)

abbrev onBall (x : Ball A r) := X x.val

omit [FiniteDimensional ℂ E] [MeasurableSpace A] [BorelSpace A] in
theorem continuous_ball (z : E) : Continuous fun x ↦ onBall X r x z :=
  (point X z).continuous_of_finiteDimensional.comp continuous_subtypeVal

include rot in
omit [FiniteDimensional ℂ E] in
theorem invariant_ball : RightInvariant (measure A r) (onBall X r) G := by
  intro g hg φ _ z
  obtain ⟨a, ha⟩ := rot g hg
  have h := rotate r a (fun x ↦ φ (X x z))
  simp_rw [ha] at h
  exact h

include unit pol rot in
theorem ball_span (hu : ‖u‖ < r) (d : ℕ) :
    fixed G d = Submodule.span ℂ
      (Set.range fun v : E ↦ moment (measure A r) (onBall X r) (power d v)) := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hu
  have := Radial.finite A r
  have := full_support A r hr
  have : CompactSpace (Ball A r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply fixed_span (measure A r) (onBall X r) (continuous_ball X r)
    (invariant_ball X rot r)
  · refine ⟨⟨u, by simpa using hu.le⟩, fun z ↦ ?_⟩
    change X u z = z
    rw [unit, one_apply_eq_self]
  exact dense_ball r pol hr

end Volume

include unit pol rot in
theorem odd_fixed {d : ℕ} (hd : Odd d) : fixed G d = ⊥ := by
  let := borel A
  have : BorelSpace A := ⟨rfl⟩
  let r := ‖u‖ + 1
  rw [ball_span X rot pol unit r (by unfold r; linarith) d]
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨v, rfl⟩
  show moment _ _ _ = 0
  exact funext fun z ↦ Radial.odd r (matrixForm X v z) hd

include unit pol rot in
theorem quadratic_generation (n : ℕ) :
    fixed G (2*n) ≤ Submodule.span ℂ (Set.range fun q : fixed G 2 ↦ q.val ^ n) := by
  let := borel A
  have : BorelSpace A := ⟨rfl⟩
  let r := ‖u‖ + 1
  have hu : ‖u‖ < r := by unfold r; linarith
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hu
  have := Radial.finite A r
  have : CompactSpace (Ball A r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  rw [ball_span X rot pol unit r hu (2*n)]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, rfl⟩
  let q : fixed G 2 := ⟨_, moment_fixed (measure A r) (onBall X r)
    (continuous_ball X r) (invariant_ball X rot r) (power_mem (d := 2) v)⟩
  obtain ⟨c, hc⟩ := Radial.even (A := A) r hr n
  have e : moment (measure A r) (onBall X r) (power (2*n) v) = c • q.val ^ n := by
    funext z
    rw [Pi.smul_apply, Pi.pow_apply]
    exact hc (matrixForm X v z)
  change moment (measure A r) (onBall X r) (power (2*n) v) ∈ _
  rw [e]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self q))

end BMSZ.Howe.Fischer
