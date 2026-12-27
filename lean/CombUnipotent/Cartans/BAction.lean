import CombUnipotent.Cartans.BSplit

/-! # The action of the real Weyl group on type B finite parameters -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

variable {T A S R : Type}

private def pairPerm (g : H T) := (mem_H.mp g.property).1.choose

private theorem pairPerm_apply (g : H T) (x : Doubled T) :
    (g.val.π x).1 = pairPerm g x.1 := (mem_H.mp g.property).1.choose_spec x

/-- Forget the swaps and common signs within each complex pair. -/
def onPairs (T : Type) : H T →* Perm T where
  toFun := pairPerm
  map_one' := by
    ext i
    exact (pairPerm_apply 1 (i,false)).symm
  map_mul' g h := by
    ext i
    change pairPerm (g*h) (i,false).1 = pairPerm g (pairPerm h (i,false).1)
    rw [← pairPerm_apply, ← pairPerm_apply h, ← pairPerm_apply]
    rfl

theorem pair_index (g : H T) (x : Doubled T) :
    (g.val.π x).1 = onPairs T g x.1 := pairPerm_apply g x

theorem onPairs_onto (p : Perm T) : ∃ g : H T, onPairs T g = p := by
  let g : H T := ⟨permute (both p p), mem_H.mpr
    ⟨⟨p,by rintro ⟨i,_|_⟩ <;> rfl⟩,fun _ ↦ rfl⟩⟩
  exact ⟨g,Equiv.ext fun i ↦ (pair_index g (i,false)).symm⟩

abbrev RealWeyl (T A S R : Type) :=
  ((H T × SignedPerm A) × SignedPerm S) × SignedPerm R

/-- A compact coordinate must be good. Each complex pair has one common color. -/
@[ext] structure Assignment (T A : Type) where
  pairs : T → Bool
  split : Split A

namespace Assignment
def act (g : RealWeyl T A S R) (x : Assignment T A) : Assignment T A :=
  ⟨fun i ↦ x.pairs ((onPairs T g.1.1.1).symm i), Split.act g.1.1.2 x.split⟩

instance : MulAction (RealWeyl T A S R) (Assignment T A) where
  smul := act
  one_smul x := by
    change Assignment.mk (fun i ↦ x.pairs ((onPairs T 1).symm i)) (Split.act 1 x.split) = x
    rw [map_one,Split.one]
    rfl
  mul_smul g h x := by
    apply Assignment.ext
    · change (fun i ↦ x.pairs ((onPairs T (g.1.1.1*h.1.1.1)).symm i)) = _
      rw [map_mul]
      rfl
    · exact Split.mul _ _ _

variable (g : RealWeyl T A S R) (x : Assignment T A)
theorem pairs_image (i : T) : (g • x).pairs (onPairs T g.1.1.1 i) = x.pairs i :=
  congrArg x.pairs ((onPairs T g.1.1.1).symm_apply_apply i)

theorem split_image (i : A) :
    (g • x).split (g.1.1.2.π i) = (x.split i).turn (g.1.1.2.ε i) :=
  Split.at_image _ _ _

def colors (x : Assignment T A) (i : A) := (x.split i).color

theorem colors_image (i : A) : (g • x).colors (g.1.1.2.π i) = x.colors i := by
  unfold colors
  rw [split_image,SplitSlot.color_turn]

end Assignment

section Fibers
variable {I J : Type} [Fintype I] (f : I → J)

def occurrences (f : I → J) (j : J) : ℕ := Fintype.card {i // f i = j}

theorem occurrences_total [Fintype J] : ∑ j, occurrences f j = Fintype.card I := by
  rw [← Fintype.card_congr (sigmaFiberEquiv f),Fintype.card_sigma]
  rfl

theorem occurrences_iff (h : I → J) :
    occurrences f = occurrences h ↔ ∃ p : Perm I, ∀ i, h (p i) = f i := by
  constructor
  · intro he
    let e (j : J) : {i // f i = j} ≃ {i // h i = j} :=
      Fintype.equivOfCardEq (congrFun he j)
    exact ⟨(sigmaFiberEquiv f).symm.trans ((sigmaCongrRight e).trans (sigmaFiberEquiv h)),
      fun i ↦ (e (f i) ⟨i,rfl⟩).property⟩
  · rintro ⟨p,hp⟩
    funext j
    exact Fintype.card_congr (subtypeEquiv p (fun i ↦ by rw [hp]))

end Fibers

namespace Assignment

variable [Fintype T] [Fintype A]

/-- The two compact factors act trivially on this part of the parameter. -/
theorem orbit_iff (S R : Type) (x y : Assignment T A) :
    (∃ g : RealWeyl T A S R, g • x = y) ↔
    occurrences x.pairs = occurrences y.pairs ∧ occurrences x.colors = occurrences y.colors := by
  rw [occurrences_iff,occurrences_iff]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨_,pairs_image g x⟩,⟨_,colors_image g x⟩⟩
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    obtain ⟨g,rfl⟩ := onPairs_onto p
    choose z hz ht using fun i ↦ SplitSlot.same_color.mp (hq i).symm
    let w : RealWeyl T A S R := (((g,⟨q,z,hz⟩),1),1)
    refine ⟨w,Assignment.ext ?_ ?_⟩
    · funext i
      obtain ⟨j,rfl⟩ := (onPairs T g).surjective i
      exact (pairs_image w x j).trans (hp j).symm
    · funext i
      obtain ⟨j,rfl⟩ := q.surjective i
      exact (split_image w x j).trans (ht j)

end Assignment

end BMSZ.Counting.CartanB
