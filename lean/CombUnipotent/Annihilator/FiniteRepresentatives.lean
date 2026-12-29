import CombUnipotent.Annihilator.Characters

/-! # A small exhaustive set of finite tensor factors -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {n : ℕ} {M N : Fibre D.U}

theorem Flag.Roots.transfer_weights (h : Equivalent M N) {s : Multiset Q.Q}
    (hw : Flag.Roots.WeightsOf (B := B) Q.Q M s) :
    Flag.Roots.WeightsOf (B := B) Q.Q N s := by
  obtain ⟨e,he⟩ := h
  obtain ⟨k,b,w,hw,hb⟩ := hw
  refine ⟨k,b.map e,w,hw,fun H i ↦ ?_⟩
  rw [Basis.map_apply,← he,← map_smul,← map_sub]
  have hm := Submodule.mem_map_of_mem (f := e.toLinearMap) (hb H i)
  rw [Submodule.map_span,Set.image_image] at hm
  exact hm

def finiteFibre (a : D.U →ₐ[ℂ] Module.End ℂ (Fin n → ℂ)) : Fibre D.U where
  V := Fin n → ℂ
  d := a

structure FiniteFactor (Q : R.Lattice) where
  dim : ℕ
  action : D.U →ₐ[ℂ] Module.End ℂ (Fin dim → ℂ)
  weights : Multiset Q.Q
  valid : Flag.Roots.WeightsOf (B := B) Q.Q (finiteFibre action) weights

theorem small_factor {s : Multiset Q.Q} (h : Flag.Roots.WeightsOf (B := B) Q.Q M s) :
    ∃ f : FiniteFactor Q, Equivalent M (finiteFibre f.action) ∧ f.weights = s := by
  let k := h.choose
  let b : Basis (Fin k) ℂ M.V := h.choose_spec.choose
  let e := b.equivFun
  let a := (e.conjAlgEquiv ℂ).toAlgHom.comp M.d
  have he : Equivalent M (finiteFibre a) := by
    refine ⟨e,fun u x ↦ ?_⟩
    change e (M.d u x) = e (M.d u (e.symm (e x)))
    rw [e.symm_apply_apply]
  exact ⟨⟨k,a,s,Flag.Roots.transfer_weights he h⟩,he,rfl⟩

def finiteFactors (Q : R.Lattice) : Tensors Q where
  F := FiniteFactor Q
  obj f := finiteFibre f.action
  weights f := f.weights
  valid f := f.valid
  complete _ _ h := small_factor h

end BMSZ.Counting.Continuation.AV
