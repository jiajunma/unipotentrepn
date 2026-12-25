import CombUnipotent.Orbit.Conjugate

/-! # The relative centralizer index in the original coordinates -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {e : V ≃ₗ[ℂ] W}
  {X : Module.End ℂ V} {Y : Module.End ℂ W}

def autEquiv (e : V ≃ₗ[ℂ] W) : (V ≃ₗ[ℂ] V) ≃* (W ≃ₗ[ℂ] W) where
  toFun g := (e.symm.trans g).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' f g := by ext x; simp

theorem aut_apply (e : V ≃ₗ[ℂ] W) (a : V ≃ₗ[ℂ] V) (x : V) :
    autEquiv e a (e x) = e (a x) := by
  change e (a (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem aut_map {P : Subgroup (V ≃ₗ[ℂ] V)} {Q : Subgroup (W ≃ₗ[ℂ] W)}
    (h : ∀ a ∈ P, autEquiv e a ∈ Q) (k : ∀ b ∈ Q, autEquiv e.symm b ∈ P) :
    P.map (autEquiv e).toMonoidHom = Q := by
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩; exact h a ha
  · intro hb
    exact ⟨_,k b hb,(autEquiv e).apply_symm_apply b⟩

theorem aut_fix (e : V ≃ₗ[ℂ] W) (P : Submodule ℂ V) :
    (fixSpace P).map (autEquiv e).toMonoidHom = fixSpace (P.map e.toLinearMap) := by
  apply aut_map
  · intro a ha y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [aut_apply,Submodule.mem_map_equiv,Submodule.mem_map_equiv,
      e.symm_apply_apply,e.symm_apply_apply]
    exact ha x
  · intro b hb x
    have hh := hb (e x)
    rw [Submodule.mem_map_equiv,Submodule.mem_map_equiv,e.symm_apply_apply] at hh
    exact hh

namespace Conjugate

theorem centralizes (h : Conjugate C D X Y e) (a : V ≃ₗ[ℂ] V)
    (ha : a ∈ realCentralizer C X) : autEquiv e a ∈ realCentralizer D Y := by
  have hp : Preserves C C a := ⟨rfl,rfl,ha.1.1,ha.1.2⟩
  refine ⟨((h.toPreserves.symm.trans hp).trans h.toPreserves).group,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [aut_apply,h.act,h.act,aut_apply,ha.2 x]

theorem centralizer (h : Conjugate C D X Y e) :
    (realCentralizer C X).map (autEquiv e).toMonoidHom = realCentralizer D Y :=
  aut_map h.centralizes h.symm.centralizes

theorem index (h : Conjugate C D X Y e) (P : Submodule ℂ V) :
    orbitIndex D Y (P.map e.toLinearMap) = orbitIndex C X P := by
  rw [orbitIndex,orbitIndex,← h.centralizer,← aut_fix]
  exact Subgroup.relIndex_map_map_of_injective _ _ (autEquiv e).injective

end Conjugate
end BMSZ.Orbit
