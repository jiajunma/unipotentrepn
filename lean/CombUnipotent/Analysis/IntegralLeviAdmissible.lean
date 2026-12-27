import CombUnipotent.Analysis.IntegralLeviRestriction

/-! # Definition 4.2 on one-dimensional fibres, using the actual square character -/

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

/-- The differential of the square of the stabilizer character, on curves
with the indicated velocity and with any lift to the cover over the identity. -/
def SquareCondition (s : Cover G C) (x : Module.End ℂ V) (χ : G → ℂ) :=
  ∀ p ∈ central C x, ∀ k, Curve s x p k →
    HasDerivAt (fun z ↦ χ (k z) ^ 2) (tr (ad p) (central C x)) 0

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem source_square (v : Vacuum s t γ w z η ν) (i : G) :
    η i ^ 2 = gradeDet C (s.rep i) 1 ^ sourceBit γ := by
  have h := v.left i
  cases γ <;> simp [sourceBit] at h ⊢ <;> first | exact h.2 | simp [h.2]

theorem Curve.derivative (h : Curve s x p k) (hp : p ∈ Infinitesimal.central C x)
    (r : Reading s x E η χ) (j : ℤ)
    (he : ∀ i, η i ^ 2 = gradeDet C (s.rep i) 1 ^ j) :
    HasDerivAt (fun z ↦ χ (k z)^2) ((j:ℂ) * tr p (C.S.eigenspace 1) +
      2 * ∑ n ∈ r.support, rowWeight r p n) 0 := by
  have hd := ((h.grade hp 1).intPow j).mul ((h.read_deriv hp r).pow 2)
  have h' := hd.derivative
  simp only [Nat.cast_ofNat] at h'
  convert h' using 1
  funext z
  rw [r.formula _ (h.central z),mul_pow,he]

omit [FiniteDimensional ℂ W] in
theorem admissible_iff (r : Reading s x E η χ) (v : Vacuum s t γ w z η ν) :
    Admissible r γ ↔ SquareCondition s x χ := by
  constructor
  · intro h p hp k hk
    rw [← h p hp]
    exact hk.derivative hp r _ (source_square v)
  intro h p hp
  obtain ⟨k,hk⟩ := curve_exists s hp
  exact (hk.derivative hp r _ (source_square v)).unique (h p hp k hk)

theorem linear_iff (r : Reading s x E 1 χ) :
    LinearAdmissible r ↔ SquareCondition s x χ := by
  have hd (p) (hp : p ∈ central C x) (k) (h : Curve s x p k) :
      HasDerivAt (fun z ↦ χ (k z)^2) (2 * ∑ n ∈ r.support, rowWeight r p n) 0 := by
    simpa only [Int.cast_zero,zero_mul,zero_add] using h.derivative hp r 0 (by simp)
  constructor
  · intro h p hp k hk
    rw [← h p hp]
    exact hd p hp k hk
  intro h p hp
  obtain ⟨k,hk⟩ := curve_exists s hp
  exact (hd p hp k hk).unique (h p hp k hk)

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
