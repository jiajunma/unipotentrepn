import CombUnipotent.Analysis.SphericalRootsWordAction

/-! # A scaled immersion of the full dimension gives a contracting chart -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}
  {V : Realization A T}

structure Immersion (V : Realization A T) (o : Order R n) where
  u : Coord n → G
  cont : Continuous u
  zero : u 0 = 1
  scale : ∀ t x, (A.a t)⁻¹ * u x * A.a t = u (dilate (w o t) x)
  D : Coord n →L[ℝ] B
  deriv : HasStrictFDerivAt (V.rep ∘ u) D 0
  inj : Function.Injective D

namespace Immersion
variable (I : Immersion V o)

def path : Probe T (Coord n) where
  f := V.proj ∘ I.u
  cont := V.continuous.comp I.cont
  zero := by rw [Function.comp_apply,I.zero,map_one]
  D := I.D
  deriv := I.deriv

omit [IsTopologicalGroup H] [FiniteDimensional ℝ B] in
theorem mem (x : Coord n) : I.u x ∈ A.N := by
  change Filter.Tendsto (fun s ↦ A.flow s (I.u x)) Filter.atTop (nhds 1)
  simp only [Axis.flow,I.scale]
  exact I.zero ▸ (I.cont.tendsto _).comp (shrink o x)

def read := (Adapted.select m o).comp I.path.tangent

theorem ker {x : Coord n} (hx : I.read x = 0) : x = 0 := by
  have hv : I.path.tangent x = 0 := by
    funext i
    rcases i with (((i|i)|i)|i)
    · exact I.path.chart_zero _ (fun y ↦ V.vanishes (I.mem y) i) x
    · obtain ⟨j,rfl⟩ := o.surjective i
      exact congrFun hx j
    · exact I.path.chart_zero _ (fun y ↦ V.center (I.mem y) i) x
    · exact I.path.chart_zero _ (fun y ↦ V.radial (I.mem y) i) x
  apply I.inj
  rw [map_zero]
  exact (I.path.tangent_spec x).symm.trans ((congrArg T.Φ hv).trans (map_zero _))

def basis : Coord n ≃L[ℝ] Coord n :=
  let h : Function.Injective I.read := (injective_iff_map_eq_zero _).mpr fun _ ↦ I.ker
  (LinearEquiv.ofBijective I.read.toLinearMap
    ⟨h,(LinearMap.injective_iff_surjective (f := I.read.toLinearMap)).mp h⟩).toContinuousLinearEquiv

def rootPath : RootPath V o where
  u := I.u
  cont := I.cont
  zero := I.zero
  scale := I.scale
  D := I.D
  deriv := I.deriv
  basis := I.basis
  frame _ _ := rfl

end Immersion
end BMSZ.Analysis.Positive.ClassicalRoots
