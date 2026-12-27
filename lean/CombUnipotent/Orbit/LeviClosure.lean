import CombUnipotent.Orbit.GeometricInduction

/-! # The Zariski closure after saturating the parabolic locus -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

namespace Zariski
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

theorem pull_linear (T : E →ₗ[ℂ] F) {f : F → ℂ} (h : f ∈ functions F) :
    (f ∘ T) ∈ functions E := by
  unfold functions at h
  induction h using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨l,rfl⟩ := hf
    exact linear (l.comp T)
  | algebraMap r => exact constant r
  | add _ _ _ _ ih ig => exact (functions E).add_mem ih ig
  | mul _ _ _ _ ih ig => exact (functions E).mul_mem ih ig

theorem continuous_linear (T : E →ₗ[ℂ] F) :
    @Continuous E F (topology E) (topology F) T := by
  rw [continuous_def]
  intro U hU x hx
  obtain ⟨f,hf,hg,hi⟩ := hU (T x) hx
  exact ⟨f ∘ T,pull_linear T hf,hg,fun _ ha ↦ hi _ ha⟩

end Zariski

namespace Levi
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {A : Set (Module.End ℂ V)} {T : Module.End ℂ V}

def saturation (C : ClassicalSpace V) (A : Set (Module.End ℂ V)) :=
  {Y | ∃ X ∈ A, SpecialOrbit C X Y}

def orbitClosure (C : ClassicalSpace V) (T : Module.End ℂ V) :=
  @closure _ (Zariski.topology (Module.End ℂ V)) {Y | SpecialOrbit C T Y}

def saturatedClosure (C : ClassicalSpace V) (A : Set (Module.End ℂ V)) :=
  @closure _ (Zariski.topology (Module.End ℂ V)) (saturation C A)

theorem conjugate_closure {X Y : Module.End ℂ V}
    (h : X ∈ orbitClosure C T) (k : SpecialOrbit C X Y) : Y ∈ orbitClosure C T := by
  let := Zariski.topology (Module.End ℂ V)
  obtain ⟨f,hf,hd,he⟩ := k
  have hh (U : Module.End ℂ V) : SpecialOrbit C U (f.conj U) :=
    ⟨f,hf,hd,fun x ↦ by simp⟩
  have hc : Continuous f.conj := Zariski.continuous_linear f.conj.toLinearMap
  have hU : {U | SpecialOrbit C T U} ⊆ f.conj ⁻¹' orbitClosure C T :=
    fun U hU ↦ subset_closure (show SpecialOrbit C T (f.conj U) from hU.trans (hh U))
  have hX : f.conj X ∈ orbitClosure C T := closure_minimal hU (isClosed_closure.preimage hc) h
  have hY : Y = f.conj X := by
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    simp [he]
  rwa [hY]

/-- Passing from a dense intersection with the parabolic locus to
the full induced variety keeps the special orbit, including its
orientation in type D. -/
theorem DenseOrbit.saturated (h : DenseOrbit C T A) :
    saturatedClosure C A = orbitClosure C T := by
  let := Zariski.topology (Module.End ℂ V)
  have he : ∃ X ∈ A, SpecialOrbit C T X := by
    by_contra hn
    have hx : {S | S ∈ A ∧ SpecialOrbit C T S} = (∅ : Set (Module.End ℂ V)) :=
      Set.eq_empty_iff_forall_notMem.mpr (fun X hx ↦ hn ⟨X,hx.1,hx.2⟩)
    obtain ⟨x,hx'⟩ := h.1
    have h₀ := h.2.2 hx'
    rw [hx,closure_empty] at h₀
    exact h₀
  obtain ⟨X,hX,ho⟩ := he
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro Y ⟨U,hU,hk⟩
    apply conjugate_closure _ hk
    have hh : {S | S ∈ A ∧ SpecialOrbit C T S} ⊆ {S | SpecialOrbit C T S} := fun _ hu ↦ hu.2
    exact closure_mono hh (h.2.2 hU)
  · exact closure_mono (fun Y hY ↦ ⟨X,hX,ho.symm.trans hY⟩)

end Levi
end BMSZ.Orbit
