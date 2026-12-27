import CombUnipotent.Unitary.GradedRealization

/-! # Realize the signed diagram on any given graded space of its signature -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

open Jordan
variable {C : Sides V} {D : Sides W} {n m : ℕ} {b : Bool} {P : Submodule ℂ V}

theorem Related.transfer (h : Related C D T N) (k : Label C T F) : Label D N F := by
  refine ⟨?_,?_,k.powers.trans h.ranks_eq⟩
  · obtain ⟨f,hf,hg⟩ := h
    intro b x
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [hf,hg,hg,hf,k.odd]
  · obtain ⟨_,hf,_⟩ := h
    exact fun i ↦ (ranks_of_similar hf i).symm.trans (k.shape i)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem zero (C : Sides V) : Label C 0 [signature C] := by
  have hz : Reverses C 0 := by intro b x; simp
  refine ⟨hz,?_,?_⟩
  · rintro (_|i)
    · rw [← hz.total,ranks_zero]
      simp [cols,rows]
    · simp [powerRank,zero_pow,cols]
  · funext i
    cases i with
    | zero => rw [powers_zero,ranks_zero]; simp [sig,fc]
    | succ i =>
      have hp : (0 : Module.End ℂ V) ^ (i+1) = 0 := zero_pow (by omega)
      rw [ranks,image,image,hp]
      simp [powers,sig]
      exact (Submodule.finrank_eq_zero.mpr range_zero).symm

theorem same_space (hs : signature C = signature D) :
    ∃ f : V ≃ₗ[ℂ] W, ∀ b x, D.p b (f x) = f (C.p b x) := by
  have he := zero C
  rw [hs] at he
  obtain ⟨f,_,hf⟩ := he.related (zero D)
  exact ⟨f,hf⟩

theorem fixed (C : Sides V) (hs : F.sig = signature C) :
    ∃ T, Label C T F := by
  obtain ⟨D,h⟩ := realize F
  obtain ⟨f,hf⟩ := same_space (h.sig.symm.trans hs)
  have he : Related D C (String.X (String.blocks F)) (f.conj (String.X (String.blocks F))) :=
    ⟨f,fun x ↦ by rw [LinearEquiv.conj_apply_apply,f.symm_apply_apply],hf⟩
  exact ⟨_,he.transfer h⟩

end BMSZ.TypeA.Induction.Graded
