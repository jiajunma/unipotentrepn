import CombUnipotent.Symmetric.MarkedMatchVelocity
import CombUnipotent.Symmetric.MarkedGenuine

/-! # Pullback of entire character families, including the determinant cover -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Det

variable {n : ℕ} {x y : Marked n} {σ : S n} {v w : Fin n → ℤ} {u : Bool}

theorem arrange_symm (σ : S n) (v : Fin n → ℤ) : arrange σ (arrange σ.symm v) = v := by
  funext i
  exact congrArg v (σ.symm_apply_apply i)

theorem arrange_back (h : arrange σ w = v) : arrange σ.symm v = w := by
  rw [← h]
  exact arrange_symm σ.symm w

theorem arrange_translate (h : arrange σ w = v) (ν : Fin n → ℤ) :
    arrange σ (translateWeight w (arrange σ.symm ν)) = translateWeight v ν := by
  rw [← h]
  funext i
  change w (σ i) + 2 * ν (σ.symm (σ i)) = w (σ i) + 2 * ν i
  rw [σ.symm_apply_apply]

namespace Matches

variable (hp : x.Matches y σ) (h : arrange σ w = v)

def pullOrdinary (δ : y.Ordinary u w) : x.Ordinary u v where
  atWeight ν := (δ.atWeight (arrange σ.symm ν)).comp (hp.relabel u).toMonoidHom
  translated ν β := by
    rw [map_add, δ.translated]
    apply MonoidHom.ext
    intro z
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.mul_apply,
      hp.relabel_lattice, arrange_symm]
  differential ν := by
    rw [← arrange_translate h ν]
    exact (hp.relabel_weight _ _).mpr (δ.differential _)

theorem pullOrdinary_apply (δ : y.Ordinary u w) (ν : Fin n → ℤ) (z : x.torus u) :
    (hp.pullOrdinary h δ).atWeight (arrange σ ν) z = δ.atWeight ν (hp.relabel u z) := by
  change δ.atWeight (arrange σ.symm (arrange σ ν)) _ = _
  exact congrArg (fun e ↦ δ.atWeight e (hp.relabel u z)) (arrange_symm σ.symm ν)

def ordinary (u : Bool) : y.Ordinary u w ≃ x.Ordinary u v where
  toFun := hp.pullOrdinary h
  invFun := hp.symm.pullOrdinary (arrange_back h)
  left_inv δ := Ordinary.ext fun ν z ↦ by
    change (hp.pullOrdinary h δ).atWeight (arrange σ ν) (hp.symm.relabel u z) = _
    rw [pullOrdinary_apply]
    exact congrArg (δ.atWeight ν) ((hp.relabel u).apply_symm_apply z)
  right_inv γ := Ordinary.ext fun ν z ↦ by
    change (hp.symm.pullOrdinary (arrange_back h) γ).atWeight (arrange σ.symm ν)
      (hp.relabel u z) = _
    rw [pullOrdinary_apply]
    exact congrArg (γ.atWeight ν) ((hp.relabel u).symm_apply_apply z)

theorem ordinary_apply (δ : y.Ordinary u w) (ν : Fin n → ℤ) (z : x.torus u) :
    (hp.ordinary h u δ).atWeight (arrange σ ν) z = δ.atWeight ν (hp.relabel u z) :=
  hp.pullOrdinary_apply h δ ν z

def pullGenuine (δ : y.Genuine w) : x.Genuine v where
  atWeight ν := (δ.atWeight (arrange σ.symm ν)).comp hp.relabelCover.toMonoidHom
  genuine ν := by
    change δ.atWeight _ (hp.relabelCover (deck x)) = _
    rw [hp.relabel_deck, δ.genuine]
  translated ν β := by
    rw [map_add, δ.translated]
    apply MonoidHom.ext
    intro z
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.mul_apply,
      hp.relabel_project, hp.relabel_lattice, arrange_symm]
  differential ν := by
    rw [← arrange_translate h ν]
    exact (hp.relabel_liftWeight _ _).mpr (δ.differential _)

theorem pullGenuine_apply (δ : y.Genuine w) (ν : Fin n → ℤ) (z : x.detCover) :
    (hp.pullGenuine h δ).atWeight (arrange σ ν) z = δ.atWeight ν (hp.relabelCover z) := by
  change δ.atWeight (arrange σ.symm (arrange σ ν)) _ = _
  exact congrArg (fun e ↦ δ.atWeight e (hp.relabelCover z)) (arrange_symm σ.symm ν)

def genuine : y.Genuine w ≃ x.Genuine v where
  toFun := hp.pullGenuine h
  invFun := hp.symm.pullGenuine (arrange_back h)
  left_inv δ := Genuine.ext fun ν ↦ MonoidHom.ext fun z ↦ by
    change (hp.pullGenuine h δ).atWeight (arrange σ ν) (hp.symm.relabelCover z) = _
    rw [pullGenuine_apply]
    exact congrArg (δ.atWeight ν) (hp.relabelCover.apply_symm_apply z)
  right_inv γ := Genuine.ext fun ν ↦ MonoidHom.ext fun z ↦ by
    change (hp.symm.pullGenuine (arrange_back h) γ).atWeight (arrange σ.symm ν)
      (hp.relabelCover z) = _
    rw [pullGenuine_apply]
    exact congrArg (γ.atWeight ν) (hp.relabelCover.symm_apply_apply z)

theorem genuine_apply (δ : y.Genuine w) (ν : Fin n → ℤ) (z : x.detCover) :
    (hp.genuine h δ).atWeight (arrange σ ν) z = δ.atWeight ν (hp.relabelCover z) :=
  hp.pullGenuine_apply h δ ν z

end Matches
end BMSZ.Counting.Symmetric.Marked
