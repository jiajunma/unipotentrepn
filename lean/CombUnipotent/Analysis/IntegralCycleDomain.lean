import CombUnipotent.Analysis.IntegralCycleTransfer

/-! # The actual domain of the compact graded cycle assignment -/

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

/-- An extension is unique, because it is polynomial after a prescribed
character twist. Only its restriction to the compact group is recorded. -/
def Extends [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
    (s : PolarOrbit.Cover G C) (ρ : K → G) (w : K → M →+ M) :=
  ∃ u : G → M →+ M, u ∘ ρ = w ∧ ∃ d : Compatible s u, d.Algebraic

def Valid (s : PolarOrbit.Cover G C) (ρ : K → G) (xs : DualPart) (w : K → M →+ M) : Prop :=
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  IsNoetherian (Poly V) M ∧ (∃ n, power M (output C xs) n = ⊥) ∧ Extends s ρ w

omit [FiniteDimensional ℂ V] in
theorem valid_iff [m : Module ℂ M] [IsScalarTower ℂ (Poly V) M] :
    Valid s ρ xs w ↔
      IsNoetherian (Poly V) M ∧ (∃ n, power M (output C xs) n = ⊥) ∧ Extends s ρ w := by
  have h : Module.compHom M (algebraMap ℂ (Poly V)) = m :=
    Module.ext' _ _ (fun c x ↦ IsScalarTower.algebraMap_smul (Poly V) c x)
  subst m
  rfl

omit [FiniteDimensional ℂ V] in
theorem valid_zero [Subsingleton M] (s : PolarOrbit.Cover G C) (ρ : K → G)
    (xs : DualPart) (w : K → M →+ M) : Valid s ρ xs w := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  have h : Compatible s (0 : G → M →+ M) := by
    constructor <;> intros <;> exact Subsingleton.elim _ _
  refine valid_iff.mpr ⟨inferInstance,⟨0,?_⟩,0,Subsingleton.elim _ _,h,fun m ↦ ?_⟩
  · exact Subsingleton.elim _ _
  exact ⟨_,Regular.Expression.constant (0:M),fun _ ↦ Subsingleton.elim _ _⟩

theorem preserve [Module ℂ M] [IsScalarTower ℂ (Poly V) M] (d : Compatible s u₁) (xs : DualPart) :
    Preserves u₁ (output C xs) := fun g p hp ↦
      ⟨_,rankIdeal_stable (s.rep g⁻¹) (fun _ h ↦ C.conj_mem_p (s.compact _) h) p hp,d.semi g p⟩

theorem valid_stable (h : Valid s ρ xs w) : Moment.Stable w (multiple M (output C xs)) := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  obtain ⟨_,_,u,rfl,d,_⟩ := valid_iff.mp h
  have hu := (preserve d xs).powers 1
  rw [power,pow_one] at hu
  exact fun k ↦ hu (ρ k)

theorem valid_short (hc : Covers s ρ) (e : Seq (S := Poly V) v w t) (h : Valid s ρ xs w) :
    Valid s ρ xs v ∧ Valid s ρ xs t := by
  let _ := Module.compHom M (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) M
  let _ := Module.compHom L (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) L
  let _ := Module.compHom N (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) N
  obtain ⟨hm,⟨n,hn⟩,u,rfl,d,hd⟩ := valid_iff.mp h
  obtain ⟨hl,hr⟩ := subquotient hc hd e
  have hp := power_iff.mp hn
  exact ⟨valid_iff.mpr ⟨isNoetherian_of_injective e.j e.inj,
      ⟨n,power_iff.mpr (hp.trans (annihilator_inj e.j e.inj))⟩,hl⟩,
    valid_iff.mpr ⟨isNoetherian_of_surjective e.q (range_eq_top.mpr e.onto),
      ⟨n,power_iff.mpr (hp.trans (annihilator_surj e.q e.onto))⟩,hr⟩⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
