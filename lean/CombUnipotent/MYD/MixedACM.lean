import CombUnipotent.MYD.MixedACMResidual
import CombUnipotent.MYD.ACUniformLabels
import CombUnipotent.MYD.QuasiCriterionLabels
import CombUnipotent.CountingProof.BlockSignsInduction

/-!
# A mixed metaplectic family with an injective pair of invariants

The weak cycle of the residual factor distinguishes its label. The general
linear character is recovered from its value at minus the identity.
Passage to the strong associated cycle has separate, explicit hypotheses.
-/

noncomputable section
namespace BMSZ.Construction.MixedAC
open DualPart Orbit Orbit.SYD Counting
open Analysis (Kind)
open scoped Classical

variable {s : Kind} {xs : DualPart} {z : Signs} {k : ℕ}

/-- The linear map in (9.38) reflects equality of integral signed cycles in
one fixed fibre. Negative coefficients are allowed. -/
theorem induce_inj {u v : Cycle} (hu : Over s xs z u) (hv : Over s xs z v)
    (hp : 0 < k) (hk : second xs ≤ k) (hq : quaternionic s → k % 2 = 0)
    (he : inductionMap s k u = inductionMap s k v) : u = v := by
  by_contra hn
  have hs : Over s xs z (u-v) := by
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_sub hx) with ha|ha
    · exact hu x ha
    · exact hv x ha
  exact hs.induce_ne_zero hp hk hq (sub_ne_zero.mpr hn) (by rw [map_sub,he,sub_self])

namespace Metaplectic
variable {d : ℕ}

/-- Two positive even good rows and one pair of odd bad rows. -/
structure Valid (d k : ℕ) : Prop where
  positive : 0 < d
  even : d % 2 = 0
  odd : k % 2 = 1

def dual (d k : ℕ) : DualPart := if d ≤ k then [k,k,d,d] else [d,d,k,k]

theorem Valid.orbit (h : Valid d k) : DualOrbit (dual d k) (root .M) := by
  obtain ⟨hd,he,ho⟩ := h
  unfold dual
  split <;> refine ⟨List.Pairwise.sortedGE ?_,?_,?_,?_⟩
  all_goals simp [root,badParity,oddRows,List.count_cons]
  all_goals omega

theorem Valid.parts (h : Valid d k) :
    good (dual d k) .M = [d,d] ∧ bad (dual d k) .M = [k] := by
  unfold dual
  split <;> simp [good,bad,root,goodRows,glColumns,parityRows,halfOther,halfPairs,
    oddRows,h.even,h.odd]

theorem Valid.good (h : Valid d k) : OrbitInput [d,d] .M := by
  rw [← h.parts.1]
  exact h.orbit.good

theorem Valid.no_four (h : Valid d k) : NoFour (dual d k) := by
  intro i hi
  rw [row,row,regular_eq h.orbit.sorted h.orbit.positive]
  have he := h.even
  have ho := h.odd
  by_cases hs : i ≤ 4
  · interval_cases i <;> unfold dual <;> split <;> simp <;> omega
  · have hl : (dual d k).length ≤ i-1 := by unfold dual; split <;> simp <;> omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hl]

theorem Valid.form (h : Valid d k) :
    Form (dual d k) .M (eqPair (d+k)) ∧ Fits (dual d k) .M (eqPair (d+k)) ∧
      reduced (dual d k) .M (eqPair (d+k)) = eqPair d := by
  have hb : nb (dual d k) .M = k := by rw [nb,h.parts.2]; simp
  refine ⟨⟨?_,rfl⟩,?_,?_⟩
  · unfold dual
    split <;> simp [eqPair,orbitDim,root] <;> omega
  · simp [Fits,hb,eqPair]
  · simp [reduced,TypeA.residual,hb,eqPair]

/-- Use the actual GL parameter, including the choice of bottom colour. -/
abbrev GLParam (h : Valid d k) := Bad.PAP (badDiagram h.orbit) .M

abbrev Residual (d : ℕ) := Labels [d,d] .M (eqPair d)

/-- The residual family really contains a cycle over two signed orbits. -/
theorem weak_two (h : OrbitInput [d,d] .M) :
    ∃ t : Residual d, (weak h (eqPair d) t).support.card = 2 := by
  obtain ⟨z,a,ha⟩ := ordinaryCycle_size_attained (s := .M) h rfl
  let e : Fin (twists [d,d] .M) := ⟨0,by simp [twists]⟩
  have hz := form_of_label (s := .M) h (z := z) (a,e)
  have he : z = eqPair d := by
    obtain ⟨h₁,h₂⟩ := hz
    change z.1 = z.2 at h₂
    simp [root,orbitDim] at h₁
    exact Prod.ext (by dsimp [eqPair]; omega) (by dsimp [eqPair]; omega)
  subst z
  have hs := simple (s := .M) h rfl (z := eqPair d) (a,e)
  refine ⟨(a,e),?_⟩
  rw [weak,weak_support (fun x hx ↦ (hs.2.2 x hx).1)]
  have hi : Set.InjOn MYD.forgetPoint (↑(ordinaryCycle h rfl (eqPair d) (a,e)).support :
      Set ILS.MarkedPoint) :=
    fun _ hx _ hy ht ↦ hs.2.1 hx hy (congrArg Subtype.val ht)
  rw [Finset.card_image_iff.mpr hi,ha e]
  simp [maxCycleSize,tieLengths,PairSupport.ties,root]

def parameters (h : Valid d k) :
    Induced h.orbit (eqPair (d+k)) ≃ GLParam h × Residual d := by
  unfold Induced
  rw [ite_eq_left h.form.2.1,h.parts.1,h.form.2.2]

def glBit (h : Valid d k) (a : GLParam h) : Bool :=
  BlockSigns.labels h.orbit a ⟨0, by simp [h.parts.2]⟩

theorem glBit_injective (h : Valid d k) : Function.Injective (glBit h) := by
  intro a b he
  apply (BlockSigns.underlying (badDiagram h.orbit) .M).injective
  apply BlockSigns.chars_injective (hs := h.orbit.gl_sorted)
  change BlockSigns.labels h.orbit a = BlockSigns.labels h.orbit b
  funext j
  have hj : j = ⟨0, by simp [h.parts.2]⟩ := by
    apply Fin.ext
    have hj := j.isLt
    have hl : (bad (dual d k) .M).length = 1 := by simp [h.parts.2]
    change j.val = 0
    omega
  rw [hj]
  exact he

theorem gl_card (h : Valid d k) : Nat.card (GLParam h) = 2 := by
  refine (Bad.card_GL h.orbit.gl_sorted (Bad.valid_gl h.orbit)).trans ?_
  rw [Bad.glCount,ite_eq_left (show Bad.free .M = true by rfl),
    show glColumns (dual d k) (root .M) = [k] from h.parts.2]
  have hk := h.odd
  rw [show first [k] = k by rfl, Finset.prod_eq_single_of_mem (k-1)
    (Finset.mem_range.mpr (by omega))]
  · simp [show k-1+1 = k by omega]
  · intro i _ hi
    simp [show k ≠ i+1 by omega]

theorem glBit_bijective (h : Valid d k) : Function.Bijective (glBit h) :=
  (Nat.bijective_iff_injective_and_card (glBit h)).mpr
    ⟨glBit_injective h, by rw [gl_card,Nat.card_eq_fintype_card,Fintype.card_bool]⟩

/-- The ratio to the fixed genuine character on the GL preimage at -I. -/
def atMinusOne (h : Valid d k) (a : GLParam h) : ℂ :=
  if glBit h a then (-1 : ℂ)^k else 1

theorem atMinusOne_injective (h : Valid d k) : Function.Injective (atMinusOne h) := by
  have ho : Odd k := Nat.odd_iff.mpr h.odd
  intro a b he
  apply glBit_injective h
  unfold atMinusOne at he
  rw [ho.neg_one_pow] at he
  cases ha : glBit h a <;> cases hb : glBit h b <;> simp [ha,hb] at he ⊢
  all_goals norm_num at he

/-- A constant for the genuine factor and the residual central character
can depend on the residual parameter. -/
def invariants (h : Valid d k) (c : Residual d → ℂ) (t : GLParam h × Residual d) :
    Cycle × ℂ :=
  (inductionMap .M k (weak h.good (eqPair d) t.2), c t.2 * atMinusOne h t.1)

theorem invariants_injective (h : Valid d k) (hk : d ≤ k)
    (c : Residual d → ℂ) (hc : ∀ t, c t ≠ 0) : Function.Injective (invariants h c) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ he
  obtain ⟨hw,ha⟩ := Prod.mk.inj he
  have ht := weak_injective h.good (eqPair d)
    (induce_inj (over h.good t) (over h.good u) (h.positive.trans_le hk) hk
      (by simp [quaternionic]) hw)
  subst u
  exact Prod.ext (atMinusOne_injective h (mul_left_cancel₀ (hc t) ha)) rfl

/-- Forgetting the central character alone loses one bit, even over
a residual cycle with two terms. -/
theorem weak_collision (h : Valid d k) (hk : d ≤ k) (c : Residual d → ℂ)
    (hc : ∀ t, c t ≠ 0) :
    ∃ (a b : GLParam h) (t : Residual d), a ≠ b ∧
      (weak h.good (eqPair d) t).support.card = 2 ∧
      (invariants h c (a,t)).1 = (invariants h c (b,t)).1 ∧
      (invariants h c (a,t)).2 ≠ (invariants h c (b,t)).2 := by
  obtain ⟨t,ht⟩ := weak_two h.good
  obtain ⟨a,ha⟩ := (glBit_bijective h).2 false
  obtain ⟨b,hb⟩ := (glBit_bijective h).2 true
  have hn : a ≠ b := fun he ↦ Bool.false_ne_true (ha.symm.trans ((congrArg _ he).trans hb))
  exact ⟨a,b,t,hn,ht,rfl,fun he ↦ hn (congrArg Prod.fst
    (invariants_injective h hk c hc (a₁ := (a,t)) (a₂ := (b,t)) (Prod.ext rfl he)))⟩

/-- The two invariants distinguish the mixed parameters of Theorem 2.3. -/
theorem mixed_injective (h : Valid d k) (hk : d ≤ k) (c : Residual d → ℂ)
    (hc : ∀ t, c t ≠ 0) : Function.Injective (invariants h c ∘ parameters h) :=
  (invariants_injective h hk c hc).comp (parameters h).injective

/-- A conditional statement about representations. The central character is
compared only on packet members and only at one fixed lift of -I. -/
theorem packet {U A : Type*} (h : Valid d k) (hk : d ≤ k)
    (f : GLParam h × Residual d → U) (hf : Function.Surjective f)
    (ac : U → A) (rank : A → Cycle) (central : U → ℂ)
    (hc : ∀ x y, ac x = ac y → central x = central y)
    (c : Residual d → ℂ) (hn : ∀ t, c t ≠ 0)
    (hw : ∀ a t, rank (ac (f (a,t))) = inductionMap .M k (weak h.good (eqPair d) t))
    (ht : ∀ a t, central (f (a,t)) = c t * atMinusOne h a) :
    Function.Injective ac := by
  intro x y he
  obtain ⟨⟨a,t⟩,rfl⟩ := hf x
  obtain ⟨⟨b,u⟩,rfl⟩ := hf y
  apply congrArg f
  apply invariants_injective h hk c hn
  exact Prod.ext ((hw a t).symm.trans ((congrArg rank he).trans (hw b u)))
    ((ht a t).symm.trans ((hc _ _ he).trans (ht b u)))

end Metaplectic
end BMSZ.Construction.MixedAC
