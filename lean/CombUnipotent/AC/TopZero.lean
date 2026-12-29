import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.Defect

/-! # Elementwise annihilators on every ideal layer -/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS Orbit.Levi
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}
  {N : Type} [AddCommGroup N] [Module (Poly V) N] {w : G → N →+ N}

/-- The denominator may depend on both the point and the vector. -/
def TopZero (Q : ClassicalSpace V) (xs : DualPart)
    (M : Type) [AddCommGroup M] [Module (Poly V) M] : Prop :=
  ∀ x ∈ Q.p, HasColumns x xs → ∀ z : M, ∃ p : Poly V, ev x p ≠ 0 ∧ p • z = 0

omit [FiniteDimensional ℂ V] in
theorem TopZero.of_powers
    (h : ∀ x ∈ Q.p, HasColumns x xs → ∀ z : M,
      ∃ p : Poly V, ev x p ≠ 0 ∧ ∃ n : ℕ, p ^ n • z = 0) :
    TopZero Q xs M := by
  intro x hp hx z
  obtain ⟨p,he,n,hn⟩ := h x hp hx z
  exact ⟨p^n,by rw [map_pow]; exact pow_ne_zero n he,hn⟩

omit [FiniteDimensional ℂ V] in
theorem TopZero.of_kernel_powers (f : M →ₗ[Poly V] N)
    (h : ∀ x ∈ Q.p, HasColumns x xs → ∀ z : M, f z = 0 →
      ∃ p : Poly V, ev x p ≠ 0 ∧ ∃ n : ℕ, p ^ n • z = 0) :
    TopZero Q xs f.ker := by
  apply TopZero.of_powers
  intro x hp hx z
  obtain ⟨p,he,n,hn⟩ := h x hp hx z.val z.prop
  exact ⟨p,he,n,Subtype.ext hn⟩

omit [FiniteDimensional ℂ V] in
theorem TopZero.layer [Module ℂ M] [IsScalarTower ℂ (Poly V) M] (h : TopZero Q xs M)
    {x : Module.End ℂ V} (hp : x ∈ Q.p) (hx : HasColumns x xs) (i : ℕ) :
    Subsingleton (Fibre (Layer M (output Q xs) i) x) := by
  let J := output Q xs
  let U := power M J i
  have hj : J ≤ (point x).asIdeal := fun p hv ↦
    RingHom.mem_ker.mpr (hv _ hp (fun j ↦ (hx j).le))
  have ht : Subsingleton (Fibre U x) := by
    have hz (z : Fibre U x) : z = 0 := by
      obtain ⟨u,rfl⟩ := (multiple U (point x).asIdeal).mkQ_surjective z
      obtain ⟨d,hd,he⟩ := h x hp hx u.val
      have he' := congrArg (multiple U (point x).asIdeal).mkQ
        (show d • u = 0 from Subtype.ext he)
      rw [map_smul,map_zero,scalar_fibre] at he'
      exact (smul_eq_zero.mp he').resolve_left hd
    exact ⟨fun z w ↦ (hz z).trans (hz w).symm⟩
  exact (layerFibre M hj i).injective.subsingleton

end BMSZ.AC.Bundles
