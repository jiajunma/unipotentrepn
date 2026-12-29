import CombUnipotent.Symmetric.MarkedDetCover

/-! # Relabel the torus and its determinant cover by an intertwining permutation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked

variable {n : ℕ} {x y : Marked n} {σ : S n}

def Matches (x y : Marked n) (σ : S n) : Prop :=
  ∀ i, y.partner (σ i) = σ (x.partner i)

namespace Matches

theorem symm (hp : x.Matches y σ) : y.Matches x σ.symm := by
  intro i
  obtain ⟨j, rfl⟩ := σ.surjective i
  rw [hp, σ.symm_apply_apply, σ.symm_apply_apply]

variable (hp : x.Matches y σ)

def point (u : Bool) (z : x.torus u) : y.torus u :=
  ⟨z.val ∘ σ.symm, fun i ↦ by
    change (z.val (σ.symm (y.partner i)) : ℂ) = _
    rw [← hp.symm i]
    exact z.property _⟩

def relabel (u : Bool) : x.torus u ≃* y.torus u where
  toFun := hp.point u
  invFun := hp.symm.point u
  left_inv z := torus_ext fun i ↦ by simp [values, point]
  right_inv z := torus_ext fun i ↦ by simp [values, point]
  map_mul' _ _ := rfl

theorem relabel_apply {u : Bool} (z : x.torus u) (i : Fin n) :
    values (hp.relabel u z) i = values z (σ.symm i) := rfl

theorem relabel_det (z : x.torus true) :
    y.determinant (hp.relabel true z) = x.determinant z := Equiv.prod_comp σ.symm z.val

def lift (g : x.detCover) : y.detCover :=
  ⟨(hp.relabel true g.val.1, g.val.2), by
    change g.val.2 ^ 2 = y.determinant (hp.relabel true g.val.1)
    rw [hp.relabel_det]
    exact g.property⟩

def relabelCover : x.detCover ≃* y.detCover where
  toFun := hp.lift
  invFun := hp.symm.lift
  left_inv g := Det.ext ((hp.relabel true).symm_apply_apply (Det.project x g)) rfl
  right_inv g := Det.ext ((hp.relabel true).apply_symm_apply (Det.project y g)) rfl
  map_mul' _ _ := rfl

theorem relabel_project (g : x.detCover) :
    Det.project y (hp.relabelCover g) = hp.relabel true (Det.project x g) := rfl

theorem relabel_phase (g : x.detCover) :
    Det.phase y (hp.relabelCover g) = Det.phase x g := rfl

theorem relabel_deck : hp.relabelCover (Det.deck x) = Det.deck y :=
  Det.ext (map_one (hp.relabel true)) rfl

end Matches

end BMSZ.Counting.Symmetric.Marked
