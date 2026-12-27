import CombUnipotent.Analysis.IntegralLeviCramer

/-! # A curve with specified velocity in every tangent direction of the stabilizer -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit
open scoped Classical Topology
open Filter

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {x p : Module.End ℂ V}
  {u v : ℂ → ℂ} {a b : ℂ} {ι : Type*}

variable {G H : Type*} [Group G] [Group H] {s : Cover G C} {t : Cover H D}
  {γ : RootType} {w z : Signs} {η : G →* ℂ} {ν : H →* ℂ} {χ : G → ℂ} {E : ILS}
  {k : ℂ → G}

/-- Only the projected matrix entries are differentiated. -/
structure Curve (s : Cover G C) (x p : Module.End ℂ V) (k : ℂ → G) : Prop where
  origin : k 0 = 1
  central : ∀ z, Central C x (s.rep (k z))
  velocity : ∀ v : V, ∀ φ : Module.Dual ℂ V,
    HasDerivAt (fun z ↦ φ (s.rep (k z) v)) (φ (p v)) 0

theorem Cayley.curve (h : Cayley s x p k) : Curve s x p k := by
  refine ⟨h.origin,h.central,fun v φ ↦ ?_⟩
  apply ((ratio_deriv p v (φ ∘ₗ p)).const_add (φ v)).congr_of_eventuallyEq
  filter_upwards [h.turn,side_near p (-(1/2))] with z ht hn
  have hs := ((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))).surjective
  obtain ⟨w,rfl⟩ := hs v
  rw [ht,ratio_eq _ _ hn]
  change φ (w + (z*(1/2)) • p w) =
    φ (w + (z*(-(1/2))) • p w) + z * φ (p w)
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem curve_exists (s : Cover G C) (hp : p ∈ central C x) : ∃ k, Curve s x p k := by
  obtain ⟨k,hk⟩ := cayley_exists s hp
  exact ⟨k,hk.curve⟩

theorem Curve.det {U : Submodule ℂ V} (h : Curve s x p k) (hu : Preserves p U)
    (hs : ∀ z, Stable (s.rep (k z)) U) :
    UnitDerivative (fun z ↦ detOn (s.rep (k z)) U) (tr p U) := by
  let g (z) := (hs z).auto.toLinearMap
  have g₀ : g 0 = 1 := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change s.rep (k 0) w = w.val
    rw [h.origin,map_one];rfl
  have hg (z) : detOn (s.rep (k z)) U = LinearMap.det (g z) := (hs z).det
  let b := Module.finBasis ℂ U
  simp_rw [hg,hu.trace,← LinearMap.det_toMatrix b,LinearMap.trace_eq_matrix_trace ℂ b]
  apply matrix_deriv
  · rw [g₀,LinearMap.toMatrix_one]
  intro i j
  obtain ⟨φ,hφ⟩ := (b.coord i).exists_extend
  simp_rw [LinearMap.toMatrix_apply,← Module.Basis.coord_apply,← hφ]
  exact h.velocity (b j) φ

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
