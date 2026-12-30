import CombUnipotent.Orbit.Eigenflag.SaturatedGraphLength
import Mathlib.RingTheory.Localization.Ideal

/-! # The scheme closure of a punctured graph image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable {A : Type*} [CommRing A] {s : A}

/-- The ideal defining the scheme closure of the restriction of the
equations to the principal open. -/
def punctured_ideal (J : Ideal A) (s : A) : Ideal A :=
  (J.map (algebraMap A (Localization.Away s))).comap (algebraMap A (Localization.Away s))

theorem punctured_ideal_mem (J : Ideal A) (x : A) :
    x ∈ punctured_ideal J s ↔ ∃ m : ℕ, s ^ m * x ∈ J := by
  rw [punctured_ideal,Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers s)]
  constructor
  · rintro ⟨_,⟨m,rfl⟩,h⟩
    exact ⟨m,h⟩
  · rintro ⟨m,h⟩
    exact ⟨_,⟨m,rfl⟩,h⟩

/-- The saturation has the same action on any module on which the
parameter acts injectively. -/
theorem punctured_ideal_annihilates {M : Type*} [AddCommGroup M] [Module A M]
    (hs : Function.Injective (fun x : M ↦ s • x)) {J : Ideal A}
    (hj : J ≤ Module.annihilator A M) :
    punctured_ideal J s ≤ Module.annihilator A M := by
  intro a ha
  obtain ⟨m,h⟩ := (punctured_ideal_mem J a).mp ha
  rw [Module.mem_annihilator]
  intro x
  have hx : s ^ m • (a • x) = 0 := by
    rw [← mul_smul]
    exact Module.mem_annihilator.mp (hj h) x
  clear h
  induction m with
  | zero => rwa [pow_zero,one_smul] at hx
  | succ m ih =>
    rw [pow_succ',mul_smul] at hx
    exact ih (hs (hx.trans (smul_zero s).symm))

variable {R K σ : Type} [CommRing R] [Field K] [Algebra K R]
  {ι : Type*} {z : R} {n m : ℕ}
  {v : R →ₐ[K] (ι → MvPowerSeries σ K)}
  {g : MvPowerSeries σ K →ₐ[K] R} {j : σ} {J : Ideal R}

/-- Compute the defining ideal from projected evaluations. -/
theorem punctured_ideal_kernel (hs : ∀ i, v z i = X j)
    (hj : J ≤ RingHom.ker v.toRingHom)
    (hb : ∀ x, v x = 0 → z ^ m * x ∈ J) :
    punctured_ideal J z = RingHom.ker v.toRingHom := by
  classical
  have : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _
  have hn : (X j : MvPowerSeries σ K) ≠ 0 := by
    intro h
    have hz := congrArg (coeff (Finsupp.single j 1)) h
    simp [coeff_X] at hz
  ext x
  exact (punctured_ideal_mem J x).trans (saturation_kernel hs hn hj hb x).symm

/-- Empty product and positive length in a single statement, with the
quotient defined intrinsically by contraction from the open. -/
theorem punctured_graph_length [Finite ι] [Finite σ]
    (hv : power_bound v.toRingHom z n) (hs : ∀ i, v z i = X j)
    (hj : J ≤ RingHom.ker v.toRingHom)
    (hb : ∀ x, v x = 0 → z ^ m * x ∈ J)
    (hc : ∀ a i l, X j ∣ v a i - v a l)
    (hg : common_section v.toRingHom g.toRingHom) :
    (IsEmpty ι → Subsingleton (R ⧸ punctured_ideal J z)) ∧
    (Nonempty ι → special_length (Ideal.Quotient.mk (punctured_ideal J z) z)
      (Nat.card ι)) := by
  rw [punctured_ideal_kernel hs hj hb]
  exact ⟨fun _ ↦ projected_empty v,fun _ ↦ saturated_graph_length hv hs hc hg⟩

end BMSZ.Orbit.Eigenflag
