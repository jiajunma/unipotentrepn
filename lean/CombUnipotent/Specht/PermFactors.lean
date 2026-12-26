import CombUnipotent.Specht.EtaSigned
import CombUnipotent.Specht.StripMultiplicity

/-! # The setwise stabilizer of the retained letters in Pieri restriction -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Sum
variable {I J K : Type} (e : I ⊕ J ≃ K)

def permBlock : Perm I × Perm J →* Perm K :=
  project.comp ((block e).comp (permute.prodMap permute))

@[simp] theorem perm_left (x : Perm I × Perm J) (i : I) :
    permBlock e x (e (inl i)) = e (inl (x.1 i)) :=
  block_left e (permute x.1,permute x.2) i

@[simp] theorem perm_right (x : Perm I × Perm J) (j : J) :
    permBlock e x (e (inr j)) = e (inr (x.2 j)) :=
  block_right e (permute x.1,permute x.2) j

theorem perm_block (x : SignedPerm I × SignedPerm J) :
    (block e x).π = permBlock e (x.1.π,x.2.π) := rfl

def retained : I ↪ K := ⟨fun i ↦ e (inl i),fun _ _ h ↦ inl.inj (e.injective h)⟩

theorem retained_image (g : Perm K) (p : Perm I)
    (hp : ∀ k, g (retained e k) = retained e (p k)) :
    ∃ q, g = permBlock e (p,q) := by
  have hf : Fixes (coloring e) g := by
    intro k
    obtain ⟨i|j,rfl⟩ := e.surjective k
    · rw [show g (e (inl i)) = e (inl (p i)) from hp i]
      simp
    · obtain ⟨i|l,hi⟩ := e.surjective (g (e (inr j)))
      · obtain ⟨r,rfl⟩ := p.surjective i
        exact False.elim (Sum.inl_ne_inr (e.injective (g.injective ((hp r).trans hi))))
      · rw [← hi]; simp
  obtain ⟨x,hx⟩ := (block_range e (permute g)).mpr hf
  have he : g = permBlock e (x.1.π,x.2.π) :=
    (congrArg SignedPerm.π hx.symm).trans (perm_block e x)
  have ht : x.1.π = p := by
    refine Equiv.ext fun i ↦ inl.inj (e.injective ?_)
    rw [← show g (e (inl i)) = e (inl (p i)) from hp i,he,perm_left]
  exact ⟨x.2.π,ht ▸ he⟩

variable {a z n : ℕ}

theorem ordinary_pair (col : Bool) (e : Fin a ⊕ Fin z ≃ Fin n) (x) :
    ordinary col (permBlock e x) = ordinary col x.1 * ordinary col x.2 :=
  ordinary_block col e (permute x.1,permute x.2)

variable (e : Fin a ⊕ Fin z ≃ Fin n) {V W : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (Perm (Fin a)) V) (ρ : Representation ℂ (Perm (Fin n)) W)

def retainedHom : Pieri.rowSpace (retained e) σ ρ ≃ₗ[ℂ]
    IntertwiningMap (ρ.comp (permBlock e)) (σ.comp (MonoidHom.fst _ _)) where
  toFun F := {
    toLinearMap := F.val
    isIntertwining' x := LinearMap.ext (F.prop _ _ (perm_left e x)) }
  invFun F := ⟨F.toLinearMap,by
    intro g p hp v
    obtain ⟨q,rfl⟩ := retained_image e g p hp
    exact LinearMap.congr_fun (F.isIntertwining' (p,q)) v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end BMSZ.Counting.Wreath
