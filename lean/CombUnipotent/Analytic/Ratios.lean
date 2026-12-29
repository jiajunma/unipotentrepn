import CombUnipotent.Analytic.Comparison

/-! # Centrality and change of reference in Definition 2.4 -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem period_image {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (p x : L) :
    φ (periodDefect D p x) = periodDefect E (A p) (A x) := by
  unfold periodDefect neutralExp
  rw [map_mul, map_inv, hc, hc, map_smul, map_smul]

theorem neutral_of_period {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p h : L) :
    periodDefect D p ((2 : ℂ)⁻¹ • h) = neutralDefect D p h := by
  unfold periodDefect neutralDefect neutralExp
  rw [integral_half h]

theorem period_trivial_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p x : L) :
    AnalyticallyIntegral D p x ↔ SemisimpleElement x ∧ periodDefect D p x = 1 := by
  unfold AnalyticallyIntegral periodDefect
  rw [mul_inv_eq_one]

theorem defect_central_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G] {p h : L}
    (hp : PrincipalGenerators p) (hs : SemisimpleElement h) :
    neutralDefect D p h ∈ Subgroup.center G ↔ EvenWeights h := by
  rw [← central_iff_even D hs]
  have hP : neutralExp D p ∈ Subgroup.center G := principal_central D hp
  constructor
  · intro hdef
    have h' := (Subgroup.center G).mul_mem hdef hP
    simpa only [neutralDefect, mul_assoc, inv_mul_cancel, mul_one] using h'
  · intro hX
    exact (Subgroup.center G).mul_mem hX ((Subgroup.center G).inv_mem hP)

theorem defect_change_base {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p q h : L) :
    neutralDefect D q h = neutralDefect D p h * neutralDefect D q p := by
  simp only [neutralDefect, mul_assoc, inv_mul_cancel_left]

theorem defect_conjugation {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G] {p : L}
    (hp : PrincipalGenerators p) (k : G) (h : L) :
    neutralDefect D p (D.adj k h) = k * neutralDefect D p h * k⁻¹ := by
  have hc := (Subgroup.center G).inv_mem (principal_central D hp)
  have hcomm := (Subgroup.mem_center_iff.mp hc) k⁻¹
  unfold neutralDefect
  rw [neutral_conjugate]
  simp only [mul_assoc]
  apply congrArg (fun x : G => k * (neutralExp D h * x))
  first | exact hcomm | exact hcomm.symm

theorem principal_even_criterion {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {p : L} (hp : PrincipalGenerators p)
    (h : L) :
    D.adj (neutralDefect D p h) = 1 ↔ D.adj (neutralExp D h) = 1 := by
  simp [neutralDefect, map_mul, map_inv, principal_fixed D hp]

theorem defect_choice {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] {p p' u u' v v' : L} (hp : PrincipalGenerators p) (t : Triple p u v)
    (s : Triple p' u' v') (hu : u' ∈ adjointOrbit D u) (h : L) :
    neutralDefect D p' h = neutralDefect D p h := by
  unfold neutralDefect
  rw [principal_independent D hp t s hu]

end BMSZ.Counting.Analytic
