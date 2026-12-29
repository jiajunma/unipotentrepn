import CombUnipotent.Howe.FirstMaps

/-!
# The two commutants on the joint lowest space

Extend an equivariant endomorphism by the compact retraction. In the
equal-degree triangular formula the raised part kills the lowest
space pointwise. Thus the entire mixed part agrees with the given
endomorphism there. We never need the individual mixed lifts to
preserve the chosen complement.
-/

noncomputable section
namespace BMSZ.Howe.Lowest
open Module

variable {E M K L : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [Group K] [Group L] [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] {P : Split E} {H : ClassicalSpace E}
  {G B : Set (End ℂ E)} {s : P.Symmetry H G} {t : P.Symmetry H B}
  {d : ℕ} {D : ℕ → Submodule ℂ M} {Y : ∀ n, P.Grade n ≃ₗ[ℂ] D n}
  {Z : Submodule ℂ M} (J : Lowest (D d) Z)
  {π : K →* (M →L[ℂ] M)} {σ : L →* (M →L[ℂ] M)}
  {h : ∀ n, InvariantUnder π (D n)} {l : ∀ n, InvariantUnder σ (D n)}
  {j : InvariantUnder π J.space} {k : InvariantUnder σ J.space}

theorem first_mixed (hz : InvariantUnder π Z) (hf : J.First h j)
    (a : s.Models h Y) (hg : QuadraticInvariants G)
    (f : End ℂ J.space) (he : j.Endomorphism f) :
    ∃ T ∈ Submodule.span ℂ {T : End ℂ (P.Grade d) | P.MixedLift H G T},
      ∀ v : J.space, T ((Y d).symm (J.incl v)) = (Y d).symm (J.incl (f v)) := by
  have hF : (h d).Maps (h d) (J.incl.comp (f.comp J.proj)) :=
    (J.incl_maps (h d) j).comp ((show j.Maps j f from he).comp (J.proj_maps (h d) hz j))
  obtain ⟨F, hF, e⟩ := a.lift hF
  obtain ⟨R, hr, T, ht, rfl⟩ := Submodule.mem_sup.mp (triangular_equal s hg F hF)
  refine ⟨T, ht, fun v ↦ ?_⟩
  have hu := e ((Y d).symm (J.incl v))
  rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearMap.comp_apply, J.fixed,
    LinearMap.add_apply, hf.raised J a R hr v, zero_add] at hu
  exact (Y d).eq_symm_apply.mpr hu

theorem commuting (hz : InvariantUnder π Z) (hw : InvariantUnder σ Z)
    (hf : J.First h j) (hl : J.First l k)
    (a : s.Models h Y) (b : t.Models l Y) (hg : QuadraticInvariants G)
    (hb : QuadraticInvariants B)
    (hc : ∀ T U : End ℂ (P.Grade d), P.MixedLift H G T → P.MixedLift H B U →
      T.comp U = U.comp T) : j.Commuting k := by
  intro f g he hu v
  obtain ⟨T, ht, et⟩ := J.first_mixed hz hf a hg f he
  obtain ⟨U, hu, eu⟩ := J.first_mixed hw hl b hb g hu
  have hm : Commute T U := Commute.span_left (fun R hr ↦
    Commute.span_right (fun S hs ↦ show Commute R S from hc R S hr hs) U hu) T ht
  have hw := DFunLike.congr_fun hm.eq ((Y d).symm (J.incl v))
  change T (U ((Y d).symm (J.incl v))) = U (T ((Y d).symm (J.incl v))) at hw
  rw [eu, et, et, eu] at hw
  exact Subtype.ext (congrArg (fun z : D d ↦ z.val) ((Y d).symm.injective hw))

end BMSZ.Howe.Lowest
