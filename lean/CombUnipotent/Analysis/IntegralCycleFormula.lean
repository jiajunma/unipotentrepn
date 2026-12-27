import CombUnipotent.Analysis.IntegralPolarUpper
import CombUnipotent.Analysis.IntegralCycleConstruct

/-! # The compact cycle assignment fulfils the first-layer orbit formula -/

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
variable {B : Type*} [AddCommGroup B] [PartialOrder B]
universe w'
variable [IsOrderedAddMonoid B]

/-- The formula required in §8.16 only has to be identified on the reduced modules.
Its domain and independence of the compact extension have already been proved. -/
theorem Reduced.formula (R : Reduced.{u} (dualCover s) xs B) (hρ : Covers (dualCover s) ρ)
    (T : OrbitTable.{u,w'} s xs B)
    (h : ∀ {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
      [IsScalarTower ℂ (Poly V) M] [IsNoetherian (Poly V) M]
      {u : G → M →+ M} (d : Compatible (dualCover s) u),
      d.Algebraic → output C xs ≤ Module.annihilator (Poly V) M →
      R.value d = ∑ j, T.atPoint d j) :
    T.Formula ((R.associated hρ).via ρ) where
  coherent d ha hm := valid_iff.mpr ⟨inferInstance,hm,_,rfl,d,ha⟩
  fibre d ha hv hi := by
    have hN := (valid_iff.mp ((R.domain hρ _).mp hv)).1
    exact (R.thin hρ ha hv hi).trans (h d ha hi)

end BMSZ.Analysis.SectionTen.Moment.Cycle
