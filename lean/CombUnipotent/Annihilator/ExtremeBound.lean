import CombUnipotent.Annihilator.PairingLength
import CombUnipotent.Annihilator.DominantFlag

/-! # Extremal tensor factors for arbitrary integral weights -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable [Fintype R.weyl] {μ ν : B.Weight}
variable {Q : R.Lattice}


omit [Fintype R.weyl] in
theorem lower_coset (x y : B.Weight) (l : List R.positive)
    (e : x + (l.map Subtype.val).sum = y) : y - x ∈ R.rootLattice := by
  rw [← e,add_sub_cancel_left]
  clear e
  induction l with
  | nil => exact R.rootLattice.zero_mem
  | cons a l ih => exact R.rootLattice.add_mem (AddSubgroup.subset_closure a.prop) ih

/-- All the weights of the chosen module are in the extremal root
coset and have at most the square length of the extremal weight. -/
theorem extreme_bound (T : Tensors Q) (δ : Q.Q) :
    ∃ f, (T.weights f).count δ = 1 ∧ ∀ β ∈ T.weights f,
      β.val - δ.val ∈ R.rootLattice ∧ R.pairing β.val β.val ≤ R.pairing δ.val δ.val := by
  obtain ⟨u,hu⟩ := R.root_geometry.hasDominant Q δ.val
  let θ := Q.linear u δ
  obtain ⟨_,f,_,_,_,hc,hs⟩ := T.dominant_representative θ hu
  have hi : Function.Injective (Q.linear u) := by
    intro a b he
    exact Subtype.ext (u.val.injective (congrArg Subtype.val he))
  have ha := Multiset.count_map_eq_count' (Q.linear u) (T.weights f) hi δ
  rw [T.invariantCharacters u f] at ha
  change (T.weights f).count θ = (T.weights f).count δ at ha
  rw [hc] at ha
  have hm : δ ∈ T.weights f := Multiset.count_pos.mp (by rw [← ha]; exact Nat.one_pos)
  have low (β : Q.Q) (hβ : β ∈ T.weights f) :
      ∃ l : List R.positive, β.val + (l.map Subtype.val).sum = θ.val := by
    by_cases he : β = θ
    · exact ⟨[],by simp [he]⟩
    obtain ⟨l,_,hl⟩ := hs β hβ he
    exact ⟨l,hl⟩
  refine ⟨f,ha.symm,?_⟩
  intro β hβ
  obtain ⟨w,hwd⟩ := R.root_geometry.hasDominant Q β.val
  have ht : Q.linear w β ∈ T.weights f := by
    rw [← T.invariantCharacters w f]
    exact Multiset.mem_map.mpr ⟨β,hβ,rfl⟩
  constructor
  · obtain ⟨l,hl⟩ := low β hβ
    obtain ⟨m,hm'⟩ := low δ hm
    have H := R.rootLattice.sub_mem (R.lower_coset _ _ m hm') (R.lower_coset _ _ l hl)
    rwa [show θ.val - δ.val - (θ.val - β.val) = β.val - δ.val by abel] at H
  obtain ⟨l,hl⟩ := low _ ht
  have ht' := R.dominant_square (Q.integral θ.prop) hu
    (Q.integral (Q.linear w β).prop) hwd l hl
  change R.pairing (w.val β.val) (w.val β.val) ≤ R.pairing (u.val δ.val) (u.val δ.val) at ht'
  rwa [R.pairing_inv,R.pairing_inv] at ht'

end Flag.Roots
end BMSZ.Counting.Continuation.AV
