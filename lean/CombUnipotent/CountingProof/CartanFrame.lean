import CombUnipotent.CountingProof.CartanPair
import CombUnipotent.Orbit.OrientationUnique

/-! # Paired coordinates in the preferred quaternionic Witt basis of (6.5)–(6.7) -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

open Module ClassicalSpace Orbit Orbit.Orientation
open scoped ComplexConjugate

namespace Quaternionic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {k : ℕ} {P : Submodule ℂ V}

abbrev Witt (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  Basis (Fin (2*(2*k))) ℂ V

def phaseJ (i : Fin k ⊕ Fin k) (b : Bool) : ℂ :=
  if i.isRight == b then 1 else -1

def paired (C : ClassicalSpace V) (u : Witt k V) : Prop :=
  ∀ i : Fin k ⊕ Fin k, ∀ b : Bool,
    C.J (u (order k (i,b))) = phaseJ i b • u (order k (i,!b))

theorem paired_flag (he : C.ε = 1) (hd : C.d = -1) (x : Fin k → V)
    (i : Fin k ⊕ Fin k) (b : Bool) :
    C.J (flag C x (i,b)) = phaseJ i b • flag C x (i,!b) := by
  cases i <;> cases b <;> simp [phaseJ,flag,C.J_sq,he,hd,C.comm]

/-- Both members of each pair lie in the inducing space. The basis has
the specified volume for every choice of normalized (6.5). -/
theorem preferred [FiniteDimensional ℂ V] (hp : Isotropic C P)
    (he : C.ε = 1) (hd : C.d = -1) (hk : finrank ℂ P = 2*k)
    (hn : finrank ℂ V = 2*(2*k)) {w : Fin k ⊕ Fin k → V}
    (hw : top (gram C (qlist C w)) = 1) :
    ∃ b : Witt k V, gram C b = anti (2*(2*k)) ∧
      (∀ i, i.val < 2*k → b i ∈ P) ∧ paired C b ∧
      ∀ F : V [⋀^Fin (2*(2*k))]→ₗ[ℂ] ℂ, F (qlist C w) = F b := by
  obtain ⟨x,h⟩ := Frame.exists_of_dim hp he hd hk
  have ha := h.anti_gram hp he hd
  have hi := anti_independent ha
  have hs := hi.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,hn])
  let b : Witt k V := Basis.mk hi hs.ge
  have hb : ⇑b = flag C x ∘ (order k).symm := Basis.coe_mk ..
  have hu : ∀ F : V [⋀^Fin (2*(2*k))]→ₗ[ℂ] ℂ, F (qlist C (roots C x)) = F b :=
    fun F ↦ by rw [hb]; exact wedge_eq C x F
  have hr : gram C b = anti (2*(2*k)) := hb.symm ▸ ha
  have ht : top (gram C (qlist C (roots C x))) = 1 := by
    rw [gram_change C b,(wedge_iff b _).mp hu,hr,flag_unit,one_mul,one_mul]
  refine ⟨b,hr,?_,?_,fun F ↦ (Orientation.unique (by rw [he,hd,one_mul]) b ht hw F).trans (hu F)⟩
  · rw [hb]; exact h.first hp
  · intro i c
    rw [hb,Function.comp_apply,Function.comp_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact paired_flag he hd x i c

def entry (a : Doubled (Fin k) → ℂ) : Slot k → ℂ
  | (.inl i,b) => a (i,b)
  | (.inr i,b) => -a (i,!b)

theorem entry_partner (a : Doubled (Fin k) → ℂ) (s : Slot k) : entry a (partner s) = -entry a s := by
  rcases s with ⟨i|i,c⟩ <;> simp [entry,partner]

def diag (u : Witt k V) (a : Doubled (Fin k) → ℂ) :=
  u.constr ℂ fun i ↦ entry a ((order k).symm i) • u i

theorem diag_apply (u : Witt k V) (a : Doubled (Fin k) → ℂ) (s : Slot k) :
    diag u a (u (order k s)) = entry a s • u (order k s) := by
  rw [diag,Basis.constr_basis,Equiv.symm_apply_apply]

theorem diag_skew {u : Witt k V} (hg : gram C u = anti (2*(2*k))) (a : Doubled (Fin k) → ℂ) :
    diag u a ∈ C.g := by
  let A := diag u a
  have h : C.B.comp A LinearMap.id + C.B.comp LinearMap.id A = 0 := by
    apply u.ext
    intro i
    apply u.ext
    intro j
    obtain ⟨s,rfl⟩ := (order k).surjective i
    obtain ⟨t,rfl⟩ := (order k).surjective j
    have he : C.B (u (order k s)) (u (order k t)) = if partner s = t then 1 else 0 := by
      change gram C u _ _ = _
      rw [hg]
      simp [anti,← order_partner]
    change C.B (diag u a _) (u (order k t)) + C.B (u (order k s)) (diag u a _) = 0
    rw [diag_apply,diag_apply,map_smul,LinearMap.smul_apply,map_smul,he]
    split
    · subst t; simp [entry_partner]
    · simp
  exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun h x) y

end Quaternionic

end BMSZ.Counting.Paired
