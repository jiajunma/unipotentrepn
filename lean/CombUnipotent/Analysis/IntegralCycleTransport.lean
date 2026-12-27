import CombUnipotent.Analysis.IntegralCycleOpen

/-! # Fibre dimension along a single equivariant orbit -/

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

omit [FiniteDimensional ℂ V] [IsScalarTower ℂ (Poly V) M] in
theorem maps_fibre (d : Compatible s u₁) (hg : (s.rep g).conj x = y)
    (m : M) (hm : m ∈ multiple M (point x).asIdeal) :
    u₁ g m ∈ multiple M (point y).asIdeal := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro p hp m _
    rw [d.semi]
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    apply RingHom.mem_ker.mpr
    rw [conjugate_eval,map_inv,← hg]
    have hh : ((s.rep g)⁻¹).conj ((s.rep g).conj x) = x :=
      (s.rep g).conj.symm_apply_apply x
    rw [hh]
    exact RingHom.mem_ker.mp hp
  intro a b ha hb
  rw [map_add]
  exact Submodule.add_mem _ ha hb

def across (d : Compatible s u₁) (hg : (s.rep g).conj x = y) : Fibre M x →ₗ[ℂ] Fibre M y :=
  let U : Module.End ℂ M :=
    { toFun := u₁ g, map_add' := map_add _, map_smul' := d.linear g }
  ((multiple M (point x).asIdeal).restrictScalars ℂ).mapQ
    ((multiple M (point y).asIdeal).restrictScalars ℂ) U (fun m hm ↦ maps_fibre d hg m hm)

omit [FiniteDimensional ℂ V] in
theorem across_mk (d : Compatible s u₁) (hg : (s.rep g).conj x = y) (m : M) :
    across d hg ((multiple M (point x).asIdeal).mkQ m) =
      (multiple M (point y).asIdeal).mkQ (u₁ g m) := rfl

omit [FiniteDimensional ℂ V] in
theorem constant (d : Compatible s u₁) (hg : (s.rep g).conj x = y) :
    finrank ℂ (Fibre M x) = finrank ℂ (Fibre M y) := by
  have hgi : (s.rep g⁻¹).conj y = x := by
    rw [map_inv,← hg]
    exact (s.rep g).conj.symm_apply_apply x
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap (across d hg) (across d hgi) ?_ ?_)
  · apply LinearMap.ext
    intro m
    obtain ⟨x,rfl⟩ := (multiple M (point y).asIdeal).mkQ_surjective m
    rw [LinearMap.comp_apply,across_mk,across_mk,← d.mul,mul_inv_cancel,d.one]
    rfl
  apply LinearMap.ext
  intro m
  obtain ⟨z,rfl⟩ := (multiple M (point x).asIdeal).mkQ_surjective m
  rw [LinearMap.comp_apply,across_mk,across_mk,← d.mul,inv_mul_cancel,d.one]
  rfl

end BMSZ.Analysis.SectionTen.Moment.Cycle
