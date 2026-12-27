import CombUnipotent.Analysis.IntegralCycleTests
import CombUnipotent.Analysis.IntegralCycleMultiplicity
import CombUnipotent.Analysis.IntegralCycleSplit
import CombUnipotent.Analysis.IntegralMarkCharacterFiltered

/-! # Normalized actions of lifted probes on the actual fibres -/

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

variable {x : Module.End ℂ V} {η : G →* ℂ}

def Normal (s : PolarOrbit.Cover G C) (η : G →* ℂ) : Prop :=
  ∀ g, s.rep g = 1 → η g⁻¹ = s.vacuum g

omit [FiniteDimensional ℂ V] [IsScalarTower ℂ (Poly V) M] in
theorem Normal.descend (h : Normal s η) (ha : d.Algebraic) {g l : G}
    (he : s.rep g = s.rep l) (m : M) :
    η g⁻¹ • u₁ g m = η l⁻¹ • u₁ l m := by
  let k := g*l⁻¹
  have hk : s.rep k = 1 := by rw [show k = g*l⁻¹ from rfl,map_mul,he,map_inv,mul_inv_cancel]
  have hg : g = k*l := (inv_mul_cancel_right g l).symm
  obtain ⟨_,_,hf⟩ := ha (u₁ l m)
  have hv := hf k
  rw [hk,← map_one s.rep,hf,map_one,one_apply_eq_self,Compatible.twist_apply] at hv
  rw [hg,mul_inv_rev,map_mul,mul_smul,d.mul,h _ hk,← hv]

variable (T : RowTests s x)

omit [FiniteDimensional ℂ V] in
theorem fixes (i : T.rows) : (s.rep (T.lift i)⁻¹).conj x = x := by
  rw [map_inv]
  apply (s.rep (T.lift i)).conj.symm_apply_eq.mpr
  symm
  apply LinearMap.ext
  intro v
  change (s.rep (T.lift i)) (x ((s.rep (T.lift i)).symm v)) = x v
  rw [← (T.probe i).commute,LinearEquiv.apply_symm_apply]

def scalar (η : G →* ℂ) (i : T.rows) := η (T.lift i)⁻¹

def action (η : G →* ℂ) (d : Compatible s u₁) :=
  Characters.scale (scalar T η) (onFibre d (fixes T))

omit [FiniteDimensional ℂ V] in
theorem action_mk (d : Compatible s u₁) (η : G →* ℂ) (i : T.rows) (m : M) :
    action T η d i ((multiple M (point x).asIdeal).mkQ m) =
    (multiple M (point x).asIdeal).mkQ (η (T.lift i)⁻¹ • u₁ (T.lift i) m) := by
  rw [map_smul_of_tower]
  rfl

omit [FiniteDimensional ℂ V] in
theorem action_pair (d : Compatible s u₁) (η : G →* ℂ) (i j : T.rows) (m : M) :
    action T η d i (action T η d j ((multiple M (point x).asIdeal).mkQ m)) =
      (multiple M (point x).asIdeal).mkQ
      (η (T.lift i * T.lift j)⁻¹ • u₁ (T.lift i * T.lift j) m) := by
  rw [action_mk,action_mk,d.linear,mul_inv_rev,map_mul,d.mul,mul_smul,smul_comm]

omit [FiniteDimensional ℂ V] in
theorem system (h : Normal s η) (ha : d.Algebraic) :
    System (fun i ↦ action T η d i) where
  add i := map_add _
  scalar i c z := by
    change scalar T η i • d.fibre (fixes T i) (c • z) =
      c • (scalar T η i • d.fibre (fixes T i) z)
    rw [map_smul,smul_comm]
  square i z := by
    obtain ⟨m,rfl⟩ := (multiple M (point x).asIdeal).mkQ_surjective z
    rw [action_pair,h.descend ha (T.square i),inv_one,map_one,d.one,one_smul]
  commute i j z := by
    obtain ⟨m,rfl⟩ := (multiple M (point x).asIdeal).mkQ_surjective z
    rw [action_pair,action_pair,h.descend ha (T.commute i j)]

end BMSZ.Analysis.SectionTen.Moment.Cycle
