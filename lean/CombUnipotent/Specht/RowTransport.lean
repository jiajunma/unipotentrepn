import CombUnipotent.Specht.RowPieri

/-! # Changing models and twisting the complementary factor by sign -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : Fin a ↪ Fin n) (σ : Representation ℂ (Perm (Fin a)) V)
  (ρ : Representation ℂ (Perm (Fin n)) W)
variable {V' W' : Type} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  {σ' : Representation ℂ (Perm (Fin a)) V'} {ρ' : Representation ℂ (Perm (Fin n)) W'}

variable {σ ρ}

def transport (p : σ.Equiv σ') (q : ρ.Equiv ρ') (F : rowSpace i σ ρ) :
    rowSpace i σ' ρ' :=
  ⟨p.toLinearEquiv.toLinearMap.comp (F.val.comp q.symm.toLinearEquiv.toLinearMap),by
    intro g h hg x
    change p (F.val (q.symm (ρ' g x))) = σ' h (p (F.val (q.symm x)))
    have hq : q.symm (ρ' g x) = ρ g (q.symm x) :=
      LinearMap.congr_fun (q.symm.toIntertwiningMap.isIntertwining' g) _
    rw [hq,F.property g h hg]
    exact LinearMap.congr_fun (p.toIntertwiningMap.isIntertwining' h) _⟩

def rowCongr (p : σ.Equiv σ') (q : ρ.Equiv ρ') :
    rowSpace i σ ρ ≃ₗ[ℂ] rowSpace i σ' ρ' where
  toFun := transport i p q
  invFun := transport i p.symm q.symm
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change p.symm (p (F.val (q.symm (q x)))) = _
    rw [q.symm_apply_apply,p.symm_apply_apply]
  right_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change p (p.symm (F.val (q (q.symm x)))) = _
    rw [q.apply_symm_apply,p.apply_symm_apply]
  map_add' F H := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_add p _ _
  map_smul' c F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact map_smul p c _

def untwist {τ : Representation ℂ (Perm (Fin a)) V'} (p : σ.Equiv (signTwist τ)) :
    (signTwist σ).Equiv τ where
  toLinearEquiv := p.toLinearEquiv
  isIntertwining' h := by
    apply LinearMap.ext
    intro x
    have hp : p (σ h x) = signC h • τ h (p x) :=
      LinearMap.congr_fun (p.toIntertwiningMap.isIntertwining' h) x
    change p (signC h • σ h x) = τ h (p x)
    rw [map_smul,hp,smul_smul,signC_mul_self,one_smul]

/-- Both symmetric-group signs cancel on the retained letters. -/
def columnSpace (σ : Representation ℂ (Perm (Fin a)) V)
    (ρ : Representation ℂ (Perm (Fin n)) W) :=
  rowSpace i (signTwist σ) (signTwist ρ)

theorem mem_columnSpace {F : W →ₗ[ℂ] V} :
    F ∈ columnSpace i σ ρ ↔
      ∀ (g : Perm (Fin n)) (h : Perm (Fin a)), (∀ k, g (i k) = i (h k)) →
        ∀ x, F (ρ g x) = (signC g * signC h) • σ h (F x) := by
  change (∀ g h, (∀ k, g (i k) = i (h k)) → ∀ x,
    F (signC g • ρ g x) = signC h • σ h (F x)) ↔ _
  constructor
  · intro hf g h hg x
    have hh := congrArg (signC g • ·) (hf g h hg x)
    rwa [map_smul,smul_smul,signC_mul_self,one_smul,smul_smul] at hh
  · intro hf g h hg x
    rw [map_smul,hf g h hg,smul_smul,← mul_assoc,signC_mul_self,one_mul]

theorem column_pieri (s : Tableau a P) (t : Tableau n Q) :
    Module.finrank ℂ (columnSpace i (spechtRep s) (spechtRep t)) =
      if Vertical P Q then 1 else 0 := by
  obtain ⟨p⟩ := specht_sign_transpose s
  obtain ⟨q⟩ := specht_sign_transpose t
  unfold columnSpace
  rw [(rowCongr i (untwist p) (untwist q)).finrank_eq,
    row_pieri i (transposeTableau s) (transposeTableau t)]
  have hv : Horizontal P.transpose Q.transpose ↔ Vertical P Q :=
    horizontal_cells.trans vertical_cells.symm
  by_cases h : Vertical P Q <;> simp [hv,h]

end BMSZ.Counting.Pieri
