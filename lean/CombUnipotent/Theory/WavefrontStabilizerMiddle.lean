import CombUnipotent.Theory.WavefrontStabilizerRead

/-! # The actual real quotient action of a flag stabilizer -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable (hp : Isotropic C P)
  {g : V ≃ₗ[ℂ] V} {M : Module.End ℂ (middle C P)}

omit [FiniteDimensional ℂ V] in
theorem fixed_perp (hg : Preserves C C g) (hf : g ∈ fixSpace P) {x : V}
    (hx : x ∈ C.B.orthogonal P) : g x ∈ C.B.orthogonal P := by
  intro y hy
  obtain ⟨y,rfl⟩ := g.surjective y
  rw [hg.form]
  exact hx y ((hf y).mp hy)

def middleMap (hp : Isotropic C P) (g : V ≃ₗ[ℂ] V) : Module.End ℂ (middle C P) :=
  middleProjection hp ∘ₗ g.toLinearMap ∘ₗ (middle C P).subtype

theorem middleMap_mod (hg : Preserves C C g) (hf : g ∈ fixSpace P)
    (x : middle C P) : g x - (middleMap hp g x).val ∈ P :=
  middleProjection_perp hp (g x) (fixed_perp hg hf (middle_le _ _ x.prop))

theorem middleMap_injective (hg : Preserves C C g) (hf : g ∈ fixSpace P) :
    Function.Injective (middleMap hp g) := by
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr ?_
  intro x hx
  have h := middleMap_mod hp hg hf x
  rw [LinearMap.mem_ker.mp hx,Submodule.coe_zero,sub_zero] at h
  exact Subtype.ext (Submodule.disjoint_def.mp hp.middle_disjoint x.val ((hf _).mp h) x.prop)

def middleAction (hg : Preserves C C g) (hf : g ∈ fixSpace P) : middle C P ≃ₗ[ℂ] middle C P :=
  LinearEquiv.ofInjectiveEndo (middleMap hp g) (middleMap_injective hp hg hf)

theorem middleAction_mod (hg : Preserves C C g) (hf : g ∈ fixSpace P)
    (x : middle C P) : g x - (middleAction hp hg hf x).val ∈ P :=
  middleMap_mod hp hg hf x

end BMSZ.Theory.WavefrontRow.Incidence.Germs
