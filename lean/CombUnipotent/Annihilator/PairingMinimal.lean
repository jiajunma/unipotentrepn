import CombUnipotent.Annihilator.PairingExtension

/-!
# A simple detected subspace of a finite-dimensional invariant space

Minimize the dimension among detected subspaces. Any proper invariant
subspace has to pair trivially. An equivariant retraction would then
leave a smaller detected kernel.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV

open Module Flag.Roots
open scoped Classical

variable {G E F : Type} [Group G] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]
    {ρ : Representation ℂ G E} {τ : Representation ℂ G F}
    {U : Submodule ℂ E} {V : Submodule ℂ F}


namespace Detects

theorem avoid [Finite G] (h : Detects ρ τ U V) (hv : Preserves τ V)
    {T : Submodule ℂ F} (ht : T ≤ V) (ht' : Preserves τ T) (hn : T ≠ ⊥)
    (hz : ¬ Detects ρ τ U T) :
    ∃ W : Submodule ℂ F, W < V ∧ Preserves τ W ∧ Detects ρ τ U W := by
  obtain ⟨r,hr⟩ := JInduction.retract (inclusion ht') (fun _ _ e ↦ Subtype.ext e)
  let W := V ⊓ r.toLinearMap.ker
  refine ⟨W,lt_of_le_not_ge inf_le_left ?_,?_,?_⟩
  · intro he
    obtain ⟨x,hx,hx'⟩ := T.ne_bot_iff.mp hn
    have h0 : r (inclusion ht' ⟨x,hx⟩) = 0 := (he (ht hx)).2
    rw [hr] at h0
    exact hx' (congrArg Subtype.val h0)
  · rintro g x ⟨hx,hx'⟩
    refine ⟨hv g x hx,?_⟩
    change r (τ g x) = 0
    rw [r.isIntertwining τ _ g x,show r x = 0 from hx',map_zero]
  obtain ⟨f,x,hx,y,hy,he⟩ := h
  have ht0 : f x (r y).val = 0 :=
    Classical.byContradiction fun hne ↦ hz ⟨f,x,hx,_,(r y).prop,hne⟩
  refine ⟨f,x,hx,y - (r y).val,⟨V.sub_mem hy (ht (r y).prop),?_⟩,?_⟩
  · change r (y - inclusion ht' (r y)) = 0
    rw [map_sub,hr,sub_self]
  rw [map_sub,ht0,sub_zero]
  exact he

theorem simple [Finite G] [FiniteDimensional ℂ V] (h : Detects ρ τ U V)
    (hv : Preserves τ V) :
    ∃ S : Submodule ℂ F, S ≤ V ∧ SimpleSpace τ S ∧ Detects ρ τ U S := by
  let P (n : ℕ) := ∃ S : Submodule ℂ F,
    S ≤ V ∧ Preserves τ S ∧ Detects ρ τ U S ∧ finrank ℂ S = n
  have hex : ∃ n, P n := ⟨_,V,le_rfl,hv,h,rfl⟩
  obtain ⟨S,hS,hs,hd,he⟩ := Nat.find_spec hex
  have := Submodule.finiteDimensional_of_le hS
  have eq (T : Submodule ℂ F) (ht : T ≤ S) (ht' : Preserves τ T)
      (htd : Detects ρ τ U T) : T = S :=
    Submodule.eq_of_le_of_finrank_le ht (he.le.trans
      (Nat.find_min' hex ⟨T,ht.trans hS,ht',htd,rfl⟩))
  refine ⟨S,hS,⟨?_,hs,?_⟩,hd⟩
  · intro hz
    obtain ⟨f,x,_,y,hy,hy'⟩ := hd
    rw [hz,Submodule.mem_bot] at hy
    exact hy' (by rw [hy,map_zero])
  intro T ht ht' hn
  by_cases htd : Detects ρ τ U T
  · exact eq T ht ht' htd
  obtain ⟨W,hw,hw',hw''⟩ := hd.avoid hs ht ht' hn htd
  exact (hw.ne (eq W hw.le hw' hw'')).elim

end Detects

end BMSZ.Counting.Continuation.AV
