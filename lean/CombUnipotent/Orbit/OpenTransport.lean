import CombUnipotent.Orbit.OpenCycle

/-! # Transporting the geometric induction cycle by an isometry -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace SYD Topology

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {e : V ≃ₗ[ℂ] W}

theorem Euclidean.continuous_linear (f : V →ₗ[ℂ] W) :
    Continuous[topology V, topology W] f := by
  let := topology V
  exact of_coordinates fun l ↦ coordinate (l.comp f)

theorem Euclidean.openIn_iff {A A' : Set V} {B B' : Set W}
    (ha : ∀ x, x ∈ A ↔ e x ∈ B) (hb : ∀ x, x ∈ A' ↔ e x ∈ B') :
    OpenIn A A' ↔ OpenIn B B' := by
  let := topology V
  let := topology W
  constructor
  · rintro ⟨U,hu,he⟩
    refine ⟨_,IsOpen.preimage (continuous_linear e.symm.toLinearMap) hu,?_⟩
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← hb,he,Set.mem_inter_iff,ha,Set.mem_inter_iff,Set.mem_preimage,
      LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
  · rintro ⟨U,hu,he⟩
    refine ⟨_,IsOpen.preimage (continuous_linear e.toLinearMap) hu,?_⟩
    ext x
    rw [hb,he,Set.mem_inter_iff,← ha]
    rfl

variable {C : ClassicalSpace V} {D : ClassicalSpace W} {X : Module.End ℂ V}
  {Y : Module.End ℂ W} {P : Submodule ℂ V} {A : Set (Module.End ℂ V)}
  {B : Set (Module.End ℂ W)} {l : ℕ} {u : Cycle}

theorem Conjugate.open_iff (h : Conjugate C D X Y e)
    (ha : ∀ T, T ∈ A ↔ e.conj T ∈ B) : OpenOrbit C X A ↔ OpenOrbit D Y B := by
  have ht (T : Module.End ℂ V) : RealOrbit C X T ↔ RealOrbit D Y (e.conj T) := by
    have he := Conjugate.of_preserves h.toPreserves T
    exact ⟨fun ⟨_,g⟩ ↦ ⟨_,(h.symm.trans g).trans he⟩,
      fun ⟨_,g⟩ ↦ ⟨_,(h.trans g).trans he.symm⟩⟩
  unfold OpenOrbit
  refine and_congr ?_ (Euclidean.openIn_iff ha (fun T ↦ and_congr (ha T) (ht T)))
  constructor
  · rintro ⟨T,hT,ho⟩
    exact ⟨_,(ha T).mp hT,(ht T).mp ho⟩
  · rintro ⟨S,hS,ho⟩
    obtain ⟨T,rfl⟩ := e.conj.surjective S
    exact ⟨_,(ha T).mpr hS,(ht T).mpr ho⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem OpenCycle.map (h : OpenCycle C P A l u) (he : Preserves C D e)
    (ha : ∀ T, T ∈ A ↔ e.conj T ∈ B) : OpenCycle D (P.map e.toLinearMap) B l u := by
  constructor
  · intro p
    rw [h.support]
    constructor
    · rintro ⟨T,ht,hT,hn,ho,rfl⟩
      have g := Conjugate.of_preserves he T
      exact ⟨_,g.realElement ht,(ha _).mp hT,g.nilpotent hn,(g.open_iff ha).mp ho,
        congrArg point (g.read ht _ _).symm⟩
    · rintro ⟨S,hs,hS,hn,ho,rfl⟩
      obtain ⟨T,rfl⟩ := e.conj.surjective S
      have g := Conjugate.of_preserves he T
      exact ⟨_,g.symm.realElement hs,(ha _).mpr hS,g.symm.nilpotent hn,(g.open_iff ha).mpr ho,
        congrArg point (g.read _ hs _)⟩
  · intro S hs hS ho
    obtain ⟨T,rfl⟩ := e.conj.surjective S
    have g := Conjugate.of_preserves he T
    rw [g.index,← g.read (g.symm.realElement hs) hs]
    exact h.weight _ _ ((ha _).mpr hS) ((g.open_iff ha).mpr ho)

end BMSZ.Orbit
