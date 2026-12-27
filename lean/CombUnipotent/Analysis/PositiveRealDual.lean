import CombUnipotent.Analysis.PositiveRealTrivial

/-!
# The conjugate map between the two radical quotients

The conjugate variable gives a continuous injective map with dense range
in the right quotient. Surjectivity is only claimed when supplied on
the original spaces. The Hermitian form is the pullback of the reduced
bilinear pairing.
-/

noncomputable section
namespace BMSZ.Analysis.Positive

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  {B : Pairing E F} {J : E →L⋆[ℂ] F}
  (hc : Continuous (fun z : E × F ↦ B z.1 z.2)) (hd : DenseRange J)
  (hp : ∀ x, Nonnegative (realize B J x x))

include hc hd hp in
theorem dual_comap : B.flip.ker.comap J.toLinearMap = B.ker := by
  rw [← realize_ker hc hd hp]
  rfl

def quotientConj : (E ⧸ B.ker) →L⋆[ℂ] (F ⧸ B.flip.ker) :=
  ⟨B.ker.mapQ B.flip.ker J.toLinearMap (dual_comap hc hd hp).ge,
    B.ker.isQuotientMap_mkQ.continuous_iff.mpr
      (B.flip.ker.continuous_mkQ.comp J.continuous)⟩

@[simp] theorem quotientConj_mk (x : E) :
    quotientConj hc hd hp (B.ker.mkQ x) = B.flip.ker.mkQ (J x) := rfl

theorem quotientConj_injective : Function.Injective (quotientConj hc hd hp) := by
  intro u v huv
  obtain ⟨x,rfl⟩ := B.ker.mkQ_surjective u
  obtain ⟨y,rfl⟩ := B.ker.mkQ_surjective v
  apply (Submodule.Quotient.eq B.ker).mpr
  rw [← dual_comap hc hd hp]
  change J (x - y) ∈ B.flip.ker
  rw [map_sub]
  exact (Submodule.Quotient.eq B.flip.ker).mp huv

theorem quotientConj_dense : DenseRange (quotientConj hc hd hp) := by
  have h := B.flip.ker.mkQ_surjective.denseRange.comp hd B.flip.ker.continuous_mkQ
  intro z
  apply closure_mono _ (h z)
  rintro _ ⟨x,rfl⟩
  exact ⟨B.ker.mkQ x,rfl⟩

theorem quotientConj_surjective (h : Function.Surjective J) :
    Function.Surjective (quotientConj hc hd hp) := by
  intro z
  obtain ⟨y,rfl⟩ := B.flip.ker.mkQ_surjective z
  obtain ⟨x,rfl⟩ := h y
  exact ⟨B.ker.mkQ x,rfl⟩

theorem quotientConj_open [ContinuousAdd F] (ho : IsOpenMap J) :
    IsOpenMap (quotientConj hc hd hp) :=
  IsOpenMap.of_comp B.ker.continuous_mkQ B.ker.mkQ_surjective
    (B.flip.ker.isOpenMap_mkQ.comp ho)

theorem reduced_realization (x y : E ⧸ B.ker) :
    B.reduce y (quotientConj hc hd hp x) = onBilinearQuotient hc hd hp x y := by
  obtain ⟨a,rfl⟩ := B.ker.mkQ_surjective x
  obtain ⟨b,rfl⟩ := B.ker.mkQ_surjective y
  rfl

end BMSZ.Analysis.Positive
