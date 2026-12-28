import CombUnipotent.Theory.WavefrontLocalKRegular

/-! # Skew-part detection of a flag stabilizer near the identity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable (hp : Isotropic C P)

omit [FiniteDimensional ℂ V] in
theorem plane_idempotent (P : Submodule ℂ V) :
    ∃ U : Module.End ℂ V, U*U = U ∧ ∀ x, U x = x ↔ x ∈ P := by
  obtain ⟨L,h⟩ := P.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr P.subtype_injective)
  let U := P.subtype.comp L
  have he (x : V) : U x = x ↔ x ∈ P := by
    constructor
    · intro hx
      simpa only [hx] using (show U x ∈ P from (L x).prop)
    intro hx
    exact congrArg Subtype.val (DFunLike.congr_fun h (⟨x,hx⟩ : P))
  exact ⟨U,LinearMap.ext fun x ↦ (he (U x)).mpr (L x).prop,he⟩

omit [FiniteDimensional ℂ V] in
theorem plane_block {U : Module.End ℂ V} (hU : U*U = U) (he : ∀ x, U x = x ↔ x ∈ P)
    (A : Module.End ℂ V) : (1-U)*A*U = 0 ↔ ∀ x ∈ P, A x ∈ P := by
  constructor
  · intro h x hx
    have H := DFunLike.congr_fun h x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,(he x).mpr hx,LinearMap.sub_apply,
      one_apply_eq_self,LinearMap.zero_apply,sub_eq_zero] at H
    exact (he _).mp H.symm
  intro h
  ext x
  have hh : U x ∈ P := by
    exact (he _).mp (DFunLike.congr_fun hU x)
  rw [mul_apply_eq_comp,mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self,
    (he _).mpr (h _ hh),sub_self,LinearMap.zero_apply]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
