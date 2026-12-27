import CombUnipotent.Analysis.IntegralCycleOpen

/-! # A lifted basis and its common denominator on the orbit -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d₀ : Compatible s u₀} {d : Compatible s u₁} {d₂ : Compatible s u₂}
variable {x y : Module.End ℂ V} {g : G}

open scoped Pointwise
omit [FiniteDimensional ℂ V] in
theorem basis_lift (N : Type u)
    [AddCommGroup N] [Module (Poly V) N] [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
    [Module.Finite (Poly V) N] (x : Module.End ℂ V) :
    ∃ (b : Fin (finrank ℂ (Fibre N x)) → N) (a : Poly V), ev x a = 1 ∧
    ∀ z : N, a • z ∈ Submodule.span (Poly V) (Set.range b) := by
  have := finite_fibre N x
  let A := Module.finBasis ℂ (Fibre N x)
  let S := multiple N (point x).asIdeal
  choose b hb using fun i ↦ S.mkQ_surjective (A i)
  let T := Submodule.span (Poly V) (Set.range b)
  have hl : ⊤ ≤ T ⊔ (point x).asIdeal • (⊤ : Submodule (Poly V) N) := by
    intro z _
    let c := A.repr (S.mkQ z)
    let y := ∑ i, algebraMap ℂ (Poly V) (c i) • b i
    refine Submodule.mem_sup.mpr ⟨y,(Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨_,rfl⟩,z - y,?_,by abel⟩
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (z - y) = 0
    rw [map_sub,sub_eq_zero]
    symm
    dsimp only [y]
    rw [map_sum]
    simp_rw [map_smul,hb,IsScalarTower.algebraMap_smul]
    exact A.sum_repr _
  obtain ⟨a,ha,h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl hl
  refine ⟨b,a,?_,fun z ↦ h (Submodule.smul_mem_pointwise_smul z a _ Submodule.mem_top)⟩
  have h₁ : ev x (a - 1) = 0 := RingHom.mem_ker.mp ha
  rwa [map_sub,map_one,sub_eq_zero] at h₁

variable {r : ℕ} {a : Poly V} {b : Fin r → N}

omit [FiniteDimensional ℂ V] in
theorem basis_independent
    (hb : ∀ z : N, a • z ∈ Submodule.span (Poly V) (Set.range b))
    (ha : ev y a ≠ 0) (hd : r = finrank ℂ (Fibre N y)) :
    LinearIndependent ℂ (fun i ↦ (multiple N (point y).asIdeal).mkQ (b i)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank _ ((Fintype.card_fin r).trans hd)
  intro w _
  obtain ⟨z,rfl⟩ := (multiple N (point y).asIdeal).mkQ_surjective w
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hb z)
  have he := congrArg (multiple N (point y).asIdeal).mkQ hc
  rw [map_sum] at he
  simp_rw [map_smul,scalar_fibre N] at he
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun i ↦ (ev y a)⁻¹ * ev y (c i),?_⟩
  simp_rw [mul_smul]
  rw [← Finset.smul_sum,he,smul_smul,inv_mul_cancel₀ ha,one_smul]

end BMSZ.Analysis.SectionTen.Moment.Cycle
