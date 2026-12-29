import CombUnipotent.Analysis.NativeCategory
import CombUnipotent.Analysis.QuotientDualDescent
import CombUnipotent.Analysis.TensorQuotientGauge

/-!
# Closed quotients of smooth representations

Lift K-finite vectors by compact convolution. Pulling the (g,K)-submodules
back inside the K-finite space is then strictly order preserving. The
moderate growth proof uses the quotient seminorm in the given topology.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen

open MeasureTheory QuotientDual StarExact.Decay Moment

variable {E Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y]

namespace HarishChandra

variable {V G K I : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  {i : K →* G} {π : G →* (E →L[ℂ] E)} {ρ : G →* (Y →L[ℂ] Y)}
  {P : Paths V G I} {D : Differential P π}

theorem FiniteLength.descend [SeparatingDual ℂ Y] (h : FiniteLength (π := π) i D)
    (q : E →L[ℂ] Y) (he : ∀ g x, q (π g x) = ρ g (q x))
    (lift : ∀ y, FiniteOrbit i ρ y → ∃ x, FiniteOrbit i π x ∧ q x = y)
    (B : Differential P ρ) : FiniteLength (π := ρ) i B := by
  have hd := D.intertwines q he B
  have hf {x} (hx : x ∈ finiteSpace i π) : q x ∈ finiteSpace i ρ :=
    FiniteOrbit.map q he hx
  have hb : Stable (π := ρ) i B (finiteSpace i ρ) := by
    refine ⟨le_rfl, ?_, ?_⟩
    · intro k y hy
      obtain ⟨x, hx, rfl⟩ := lift y hy
      rw [← he]
      exact hf (h.stable.2.1 k x hx)
    intro j y hy
    obtain ⟨x, hx, rfl⟩ := lift y hy
    rw [← hd]
    exact hf (h.stable.2.2 j x hx)
  let f (M : Parts (π := ρ) i B) : Parts (π := π) i D :=
    ⟨finiteSpace i π ⊓ M.val.comap q.toLinearMap, inf_le_left,
      fun k x hx ↦ ⟨h.stable.2.1 k x hx.1, show q (π (i k) x) ∈ M.val by
        rw [he]; exact M.prop.2.1 k _ hx.2⟩,
      fun j x hx ↦ ⟨h.stable.2.2 j x hx.1, show q (D.atLine j x) ∈ M.val by
        rw [hd]; exact M.prop.2.2 j _ hx.2⟩⟩
  have hs : StrictMono f := by
    intro M N hmn
    refine lt_iff_le_not_ge.mpr ⟨fun x hx ↦ ⟨hx.1, hmn.le hx.2⟩, fun le ↦ hmn.not_ge ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := lift y (N.prop.1 hy)
    exact (show x ∈ (f M).val from le (show x ∈ (f N).val from ⟨hx, hy⟩)).2
  exact ⟨hb, (InvImage.wf f h.acc).mono (fun _ _ hlt ↦ hs hlt),
    (InvImage.wf f h.dcc).mono (fun _ _ hlt ↦ hs hlt)⟩

end HarishChandra

namespace InductionStep.ClassicalGroup

attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {A : ClassicalGroup} {d : A.CoverData} {π : A.G →* (E →L[ℂ] E)}
  {ρ : A.G →* (Y →L[ℂ] Y)} [T2Space Y] [FirstCountableTopology Y]
  (q : E →L[ℂ] Y) (ho : IsOpenMap q) (hq : Function.Surjective q)
  (he : ∀ g x, q (π g x) = ρ g (q x))
  (hc : @CompleteSpace Y (IsTopologicalAddGroup.rightUniformSpace _))

include ho hq he hc

theorem SmoothModerate.descend (a : SmoothModerate A π) : SmoothModerate A ρ := by
  have := a.poly
  have hp := polynormable_image q ho hq
  refine ⟨hp, inferInstance, inferInstance, hc, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    simp_rw [← he]
    exact q.continuous.comp (a.strong x)
  · intro γ hγ y L
    obtain ⟨x, rfl⟩ := hq y
    simp_rw [← he]
    exact a.smooth γ hγ x (L.comp q)
  intro p h
  obtain ⟨n, u, hu, h₀⟩ := a.growth (p.comp q.toLinearMap) (h.comp q.continuous)
  refine ⟨n, TensorQuotient.push q.toLinearMap hq u,
    TensorQuotient.continuous_push q hq ho hu, fun g y ↦ ?_⟩
  rw [mul_comm]
  apply Projective.le_mul_push q hq u (pow_nonneg
    (zero_le_one.trans (Symplectic.RadialGrowth.weight_one A.native.coord g)) _)
  rintro x rfl
  rw [← he, mul_comm]
  exact h₀ g x

theorem CasselmanWallach.descend (a : CasselmanWallach d π) : CasselmanWallach d ρ := by
  have m := a.toSmoothModerate.descend q ho hq he hc
  have := a.poly
  have := a.count
  have := a.separated
  have := m.poly
  have := separating (X := E)
  have := separating (X := Y)
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have hs (x) : Continuous fun k : A.native.K ↦ π (A.native.K.subtype k)⁻¹ x :=
    (a.strong x).comp continuous_subtypeVal.inv
  obtain ⟨D, hD⟩ := a.length
  obtain ⟨B⟩ := D.exists_quotient q he hq
  exact ⟨m, B, hD.descend q he (fun _ hy ↦ finite_lift (dk := A.dk) hs
    (accepts_compact hs) hq he hy) B⟩

end InductionStep.ClassicalGroup
end BMSZ.Analysis.SectionTen
