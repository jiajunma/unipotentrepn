import CombUnipotent.Theory.OrthogonalCartanAction

/-! # The active coordinates of a real orthogonal normalizer -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

variable {n r : ℕ}

variable {v : (orthogonal n (n+r)).realGroup} {q : Torus n → Torus n}

def CarriesAxis (v : (orthogonal n (n+r)).realGroup) (q : Torus n → Torus n) : Prop :=
  ∀ a, v * axis n r a = axis n r (q a) * v

def inWitt (v : (orthogonal n (n+r)).realGroup) : Witt n r ≃ₗ[ℂ] Witt n r :=
  (witt n r).trans (v.val.trans (witt n r).symm)

theorem on_coordinates (h : CarriesAxis v q) (a : Torus n) (x : Witt n r) :
    inWitt v (scale a x.1,x.2) = (scale (q a) (inWitt v x).1,(inWitt v x).2) := by
  apply (witt n r).injective
  have hi (y) : witt n r (inWitt v y) = v.val (witt n r y) :=
    (witt n r).apply_symm_apply _
  rw [hi,← diagonal_witt,← diagonal_witt,hi]
  exact congrArg (fun u ↦ u.val (witt n r x)) (h a)

/-- The common element -1 on the active coordinates acts trivially
on the extra coordinates. The latter projection therefore vanishes
on the image of the entire active space. -/
theorem vanishes (h : CarriesAxis v q) (x : Plane n) : (inWitt v (x,0)).2 = 0 := by
  have hn : scale (fun _ ↦ -1) x = -x := by ext i <;> simp [scale]
  have he := congrArg Prod.snd (on_coordinates h (fun _ ↦ -1) (x,0))
  change (inWitt v (scale (fun _ ↦ -1) x,0)).2 = (inWitt v (x,0)).2 at he
  rw [hn,show (-x,(0 : Coord r)) = -((x,0) : Witt n r) from Prod.ext rfl neg_zero.symm,
    map_neg,Prod.snd_neg] at he
  funext i
  have hi : -(inWitt v (x,0)).2 i = (inWitt v (x,0)).2 i := congrFun he i
  change _ = (0 : ℂ)
  linear_combination -hi / 2

def active (h : CarriesAxis v q) : Plane n ≃ₗ[ℂ] Plane n :=
  LinearEquiv.ofInjectiveEndo (LinearMap.fst ℂ _ _ ∘ₗ (inWitt v).toLinearMap ∘ₗ
    LinearMap.inl ℂ _ _) (by
      intro x y he
      exact congrArg Prod.fst ((inWitt v).injective
        (Prod.ext he ((vanishes h x).trans (vanishes h y).symm))))

theorem active_map (h : CarriesAxis v q) (x : Plane n) :
    inWitt v (x,0) = (active h x,0) := Prod.ext rfl (vanishes h x)

theorem active_carries (h : CarriesAxis v q) : GenuineCartan.CarriesAxis (active h) q :=
  fun a x ↦ congrArg Prod.fst (on_coordinates h a (x,0))

theorem signed (h : CarriesAxis v q) : ∃ g : SignedPerm (Fin n), ∀ a, q a = pull g a :=
  GenuineCartan.signed (active_carries h)

end BMSZ.Theory.OrthogonalCartan
