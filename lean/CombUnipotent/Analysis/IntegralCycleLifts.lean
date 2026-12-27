import CombUnipotent.Analysis.IntegralCycleTransport
import CombUnipotent.Analysis.IntegralCycleBasis

/-! # Eliminating relations among local lifts by an orbit minor -/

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

omit [FiniteDimensional ℂ V] in
theorem relation {a f : Poly V} {b : Fin (finrank ℂ (Fibre N x)) → N}
    (d : Compatible s u₂) (hp : ∀ y ∈ C.p, Below y xs → ev y f ≠ 0 →
      ∃ i ∈ C.complexK, i.conj x = y)
    (hb : ∀ z : N, a • z ∈ Submodule.span (Poly V) (Set.range b))
    (c : Fin (finrank ℂ (Fibre N x)) → Poly V) (hc : ∑ i, c i • b i = 0) (i) :
    (f * a) * c i ∈ output C xs := by
  intro y hy hcol
  rw [map_mul,map_mul]
  by_cases hn : ev y f = 0
  · rw [hn,zero_mul,zero_mul]
  by_cases ha : ev y a = 0
  · rw [ha,mul_zero,zero_mul]
  obtain ⟨k,hk,hg⟩ := hp y hy hcol hn
  obtain ⟨g,rfl⟩ := s.onto k hk
  have he := congrArg (multiple N (point y).asIdeal).mkQ hc
  rw [map_sum,map_zero] at he
  simp_rw [map_smul,scalar_fibre N] at he
  have hi := basis_independent hb ha (constant d hg)
  exact mul_eq_zero_of_right _ ((Fintype.linearIndependent_iff.mp hi (fun j ↦ ev y (c j)) he) i)

omit [Module ℂ M] [IsScalarTower ℂ (Poly V) M] in
theorem lifts [Module.Finite (Poly V) N] (d : Compatible s u₂)
    (q : M →ₗ[Poly V] N) (ho : Function.Surjective q)
    (hx : x ∈ C.p) (hcol : HasColumns x xs)
    (hi : output C xs ≤ Module.annihilator (Poly V) M) :
    ∃ (T : Submodule (Poly V) M) (a c : Poly V), ev x a = 1 ∧ ev x c = 1 ∧
      (∀ z, a • z ∈ T ⊔ q.ker) ∧ (∀ z ∈ T, q z = 0 → c • z = 0) := by
  obtain ⟨f,hf,hp⟩ := orbit_open hx hcol
  obtain ⟨b,a,ha,hb⟩ := basis_lift N x
  choose z hz using fun i ↦ ho (b i)
  refine ⟨Submodule.span (Poly V) (Set.range z),a,f*a,ha,by rw [map_mul,hf,ha,mul_one],?_,?_⟩
  · intro w
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hb (q w))
    let t := ∑ i, c i • z i
    refine Submodule.mem_sup.mpr ⟨t,(Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨_,rfl⟩,a • w - t,?_,by abel⟩
    rw [mem_ker,map_sub,map_smul]
    simp only [t,map_sum,map_smul,hz,hc,sub_self]
  intro w hw
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
  simp only [map_sum,map_smul,hz]
  intro hc
  rw [Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_smul]
  exact Module.mem_annihilator.mp (hi (relation d hp hb c hc i)) (z i)

end BMSZ.Analysis.SectionTen.Moment.Cycle
