import CombUnipotent.Analytic.QuotientChart
import CombUnipotent.Analytic.DefectLattice
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.GradedImages

/-! # Central classes, faithfulness, and the criterion modulo the full center -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem quotient_central_class {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] [PreconnectedSpace G] (hd : IsDiscrete (N : Set G)) (g : G) :
    QuotientGroup.mk' N g ∈ Subgroup.center (G ⧸ N) ↔ g ∈ Subgroup.center G := by
  constructor
  · intro hz
    exact neutral_lift_central N g hz hd
  · intro hg
    rw [Subgroup.mem_center_iff] at hg ⊢
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    simpa only [map_mul] using congrArg (QuotientGroup.mk' N) (hg x)

theorem quotient_faithful_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) [PreconnectedSpace G] :
    Function.Injective (quotientData D N hN hd).adj ↔ N = Subgroup.center G := by
  change Function.Injective (quotientAdj D N hN) ↔ N = Subgroup.center G
  rw [quotient_injective D N hN]
  exact ⟨fun h => le_antisymm hN h, fun h => h.ge⟩

theorem quotient_center_criterion {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) [PreconnectedSpace G] :
    Subgroup.center (G ⧸ N) = ⊥ ↔ N = Subgroup.center G := by
  letI : PreconnectedSpace (G ⧸ N) :=
    (QuotientGroup.mk'_surjective N).denseRange.preconnectedSpace
      (QuotientGroup.continuous_mk (N := N))
  rw [← faithful_iff (quotientData D N hN hd)]
  change Function.Injective (quotientAdj D N hN) ↔ N = Subgroup.center G
  rw [quotient_injective D N hN]
  exact ⟨fun h => le_antisymm hN h, fun h => h.ge⟩

theorem even_after_center {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    (hd : IsDiscrete (Subgroup.center G : Set G)) {p : L} (hp : PrincipalGenerators p) (O : Set L) :
    AnalyticOrbit (quotientData D (Subgroup.center G) le_rfl hd) p O ↔ EvenOrbit D O := by
  have horb : ∀ e : L,
      adjointOrbit (quotientData D (Subgroup.center G) le_rfl hd) e =
        adjointOrbit D e :=
    fun e => quotient_orbit_range D (Subgroup.center G) le_rfl e
  rw [orbit_iff (quotientData D (Subgroup.center G) le_rfl hd) hp O
    ((quotient_injective D (Subgroup.center G) le_rfl).mpr le_rfl)]
  simp only [EvenOrbit, Represents, horb]

theorem quotient_compatibility_lift {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (hn : N ≤ φ.ker) (A : L →ₗ[ℂ] M) (hc : ExpCompatible D E φ A) :
    ExpCompatible (quotientData D N hN hd) E (QuotientGroup.lift N φ hn) A := by
  intro x
  exact hc x

theorem central_cover_lift_unique {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] [PreconnectedSpace G] {H : Type*} [Group H] (φ ψ : G ⧸ N →* H)
    (he : ∀ x : L, φ (QuotientGroup.mk' N (D.exp x)) = ψ (QuotientGroup.mk' N (D.exp x))) :
    φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense (quotient_exp_generation D N)
  rintro _ ⟨x, rfl⟩
  exact he x

end BMSZ.Counting.Analytic
