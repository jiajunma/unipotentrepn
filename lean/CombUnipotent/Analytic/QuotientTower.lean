import CombUnipotent.Analytic.QuotientChart
import CombUnipotent.Analytic.DefectLattice
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.GradedImages

/-! # Transporting periods between two discrete central quotients -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem tower_compatible {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (P : Subgroup G) [P.Normal]
    (hP : P ≤ Subgroup.center G) (hz : IsDiscrete (P : Set G)) (hNP : N ≤ P) :
    ExpCompatible (quotientData D N hN hd) (quotientData D P hP hz) (QuotientGroup.map N P (MonoidHom.id G) hNP) LinearMap.id := by
  intro x
  rfl

theorem tower_surjective {G : Type*} [Group G] (N P : Subgroup G) [N.Normal] [P.Normal] (hNP : N ≤ P) :
    Function.Surjective (QuotientGroup.map N P (MonoidHom.id G) hNP) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P q
  exact ⟨QuotientGroup.mk' N g, rfl⟩

theorem tower_ker {G : Type*} [Group G] (N P : Subgroup G) [N.Normal] [P.Normal] (hNP : N ≤ P) :
    (QuotientGroup.map N P (MonoidHom.id G) hNP).ker = P.map (QuotientGroup.mk' N) := by
  exact QuotientGroup.ker_map N P (MonoidHom.id G) hNP

theorem tower_adj_compat {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (P : Subgroup G) [P.Normal]
    (hP : P ≤ Subgroup.center G) (hz : IsDiscrete (P : Set G)) (hNP : N ≤ P) (y : G ⧸ N) :
    (quotientData D P hP hz).adj ((QuotientGroup.map N P (MonoidHom.id G) hNP) y) = (quotientData D N hN hd).adj y := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
  rfl

theorem tower_period_lift {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (P : Subgroup G) [P.Normal]
    (hNP : N ≤ P) (p x : L) :
    periodDefect (quotientData D N hN hd) p x ∈ P.map (QuotientGroup.mk' N) ↔ periodDefect D p x ∈ P := by
  have hc : ExpCompatible D (quotientData D N hN hd) (QuotientGroup.mk' N)
      (LinearMap.id : L →ₗ[ℂ] L) := fun _ => rfl
  have he : QuotientGroup.mk' N (periodDefect D p x) =
      periodDefect (quotientData D N hN hd) p x :=
    period_image D (quotientData D N hN hd) (QuotientGroup.mk' N)
      (LinearMap.id : L →ₗ[ℂ] L) hc p x
  rw [← he]
  constructor
  · rintro ⟨y, hy, h⟩
    have h' := congrArg (QuotientGroup.map N P (MonoidHom.id G) hNP) h
    change (↑y : G ⧸ P) = ↑(periodDefect D p x) at h'
    exact (QuotientGroup.eq_one_iff (N := P) (periodDefect D p x)).mp
      (h'.symm.trans ((QuotientGroup.eq_one_iff (N := P) y).mpr hy))
  · intro h
    exact ⟨periodDefect D p x, h, rfl⟩

theorem tower_integral {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (P : Subgroup G) [P.Normal]
    (hP : P ≤ Subgroup.center G) (hz : IsDiscrete (P : Set G)) (hNP : N ≤ P) {p x : L}
    (hx : AnalyticallyIntegral (quotientData D N hN hd) p x) :
    AnalyticallyIntegral (quotientData D P hP hz) p x := by
  refine ⟨hx.1, ?_⟩
  first
  | exact congrArg (fun g => QuotientGroup.map N P (MonoidHom.id G) hNP g) hx.2
  | simpa [neutralExp, quotientData, map_mul, map_inv] using
      congrArg (fun g => QuotientGroup.map N P (MonoidHom.id G) hNP g) hx.2

theorem tower_defect_group {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (P : Subgroup G) [P.Normal]
    (hP : P ≤ Subgroup.center G) (hz : IsDiscrete (P : Set G)) (hNP : N ≤ P) (p h : L) :
    (defectGroup (quotientData D N hN hd) p h).map (QuotientGroup.map N P (MonoidHom.id G) hNP) = defectGroup (quotientData D P hP hz) p h := by
  exact defect_group_map (quotientData D N hN hd) (quotientData D P hP hz)
    (QuotientGroup.map N P (MonoidHom.id G) hNP) (LinearMap.id : L →ₗ[ℂ] L)
    (by intro x; rfl) p h

theorem tower_defect_kernel {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (P : Subgroup G) [P.Normal]
    (hNP : N ≤ P) (p h : L) :
    neutralDefect (quotientData D N hN hd) p h ∈ (QuotientGroup.map N P (MonoidHom.id G) hNP).ker ↔ killsDefect D P p h := by
  have hc : ExpCompatible D (quotientData D N hN hd) (QuotientGroup.mk' N)
      (LinearMap.id : L →ₗ[ℂ] L) := by
    intro x
    rfl
  change (QuotientGroup.map N P (MonoidHom.id G) hNP)
    (neutralDefect (quotientData D N hN hd) p h) = 1 ↔ killsDefect D P p h
  have he : QuotientGroup.mk' N (neutralDefect D p h) =
      neutralDefect (quotientData D N hN hd) p h :=
    neutral_defect_image D (quotientData D N hN hd) (QuotientGroup.mk' N)
      LinearMap.id hc p h
  rw [← he]
  change (↑(neutralDefect D p h) : G ⧸ P) = 1 ↔ neutralDefect D p h ∈ P
  exact QuotientGroup.eq_one_iff (N := P) (neutralDefect D p h)

end BMSZ.Counting.Analytic
