import CombUnipotent.Symmetric.MarkedVelocity
import CombUnipotent.Symmetric.MarkedFamilies

/-! # Transport of the entire family to the eigenline torus

Both equations in Definition 4.2 are imposed in numbered coordinates.
Transporting all characters through the coordinate isomorphism gives
mutually inverse maps, including when the period conditions fail.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Wreath.TypeD RealTorus
open scoped Classical

variable {n t s r : ℕ} {A : Type} [Fintype A]

def translateWeight (w ν : Fin n → ℤ) := w + fun i ↦ 2 * ν i

structure Ordinary (x : Marked n) (u : Bool) (w : Fin n → ℤ) where
  atWeight : (Fin n → ℤ) → (x.torus u →* ℂ)
  translated (ν β : Fin n → ℤ) :
    atWeight (ν + β) = atWeight ν * x.latticeChar u β
  differential (ν : Fin n → ℤ) : HasWeight (atWeight ν) (translateWeight w ν)

variable {x : Marked n} {u : Bool} {w : Fin n → ℤ}

@[ext] theorem Ordinary.ext {γ δ : x.Ordinary u w} (h : ∀ ν z, γ.atWeight ν z = δ.atWeight ν z) :
    γ = δ := by
  have he : γ.atWeight = δ.atWeight := funext fun ν ↦ MonoidHom.ext (h ν)
  cases γ
  cases δ
  cases he
  rfl

namespace Layout
variable (e : x.Layout u t s r A)

omit [Fintype A] in
theorem translate_eq (w ν : Fin n → ℤ) :
    e.weight (translateWeight w ν) = e.weight w + RealTorus.twice (e.weight ν) := by
  rw [translateWeight, map_add, weight_twice]

def pull (γ : x.Ordinary u w) : e.Families w where
  atWeight ν := (γ.atWeight ν).comp e.coordinateEquiv.toMonoidHom
  translated ν β := by
    change (γ.atWeight (ν + β)).comp _ = _ * algebraic (e.weight β)
    rw [γ.translated, algebraic_eq]
    rfl
  differential ν := by
    have h := (e.differential_iff _ _).mpr (γ.differential ν)
    rw [translate_eq] at h
    exact h

def push (γ : e.Families w) : x.Ordinary u w where
  atWeight ν := (γ.atWeight ν).comp e.coordinateEquiv.symm.toMonoidHom
  translated ν β := by
    apply MonoidHom.ext
    intro z
    change γ.atWeight (ν + β) (e.coordinateEquiv.symm z) =
      γ.atWeight ν (e.coordinateEquiv.symm z) * x.latticeChar u β z
    rw [γ.translated]
    change _ * algebraic (e.weight β) _ = _
    rw [algebraic_eq, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
  differential ν := by
    rw [← e.differential_iff, translate_eq]
    have he : ((γ.atWeight ν).comp e.coordinateEquiv.symm.toMonoidHom).comp
        e.coordinateEquiv.toMonoidHom = γ.atWeight ν := by
      apply MonoidHom.ext
      intro z
      exact congrArg _ (e.coordinateEquiv.symm_apply_apply z)
    rw [he]
    exact γ.differential ν

def ordinaryEquiv (w : Fin n → ℤ) : x.Ordinary u w ≃ e.Families w where
  toFun := e.pull
  invFun := e.push
  left_inv γ := Ordinary.ext fun ν z ↦ congrArg (γ.atWeight ν) (e.coordinateEquiv.apply_symm_apply z)
  right_inv γ := Gamma.ext (MonoidHom.ext fun z ↦
    congrArg (γ.atWeight 0) (e.coordinateEquiv.symm_apply_apply z))

def labels (h : x.circleTest u w) : x.Ordinary u w ≃ (A → Bool) :=
  (e.ordinaryEquiv w).trans (e.familyEquiv w h)

theorem labels_test (h : x.circleTest u w) (γ : x.Ordinary u w) (i : A) :
    γ.atWeight 0 (e.coordinateEquiv (signs t s r (Pi.mulSingle i (-1)))) =
      if e.labels h γ i then -1 else 1 :=
  e.mark_test w h (e.pull γ) i

end Layout

theorem ordinary_iff (x : Marked n) (u : Bool) (w : Fin n → ℤ) :
    Nonempty (x.Ordinary u w) ↔ x.circleTest u w := by
  cases u
  · exact (x.linearLayout.ordinaryEquiv w).nonempty_congr.trans (x.linearLayout.family_iff w)
  · exact (x.unitaryLayout.ordinaryEquiv w).nonempty_congr.trans (x.unitaryLayout.family_iff w)

theorem ordinary_shifted (x : Marked n) (u cv : Bool) (o : S n)
    (C : Fin n → Fin n → Prop) (w : Fin n → ℤ) :
    Nonempty (x.Ordinary u (x.shifted u cv o C w)) ↔ x.compatible u cv w :=
  (x.ordinary_iff _ _).trans (x.period_test_iff _ _ _ _ _)

end BMSZ.Counting.Symmetric.Marked
