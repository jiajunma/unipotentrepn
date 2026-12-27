import CombUnipotent.Cayley.Isotypic

/-! # Extending identities from evaluations and acting independently on all Hom spaces -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C} {s : Analysis.Kind}
open scoped TensorProduct
variable [FiniteDimensional ℂ V] (hs : RowType C s 0)

include hs in
theorem induction (t : Normal C) {P : V → Prop}
    (h : ∀ n : ℕ, ∀ f : Mult t n, ∀ u : Std n, P (f.val u))
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y)) (x : V) : P x := by
  obtain ⟨k,hk⟩ := t.raising
  obtain ⟨e,he,_⟩ := equation_9_6 hs hk
  obtain ⟨z,rfl⟩ := e.surjective x
  rw [← Finset.univ_sum_single z,map_sum]
  apply Finset.sum_induction _ _ ha hz
  intro i _
  generalize z i = w
  induction w using TensorProduct.inductionOn with
  | tmul f u => rw [he]; exact h _ f u
  | add w y hw hy =>
    rw [Pi.single_add,map_add]
    exact ha _ _ hw hy

/-- An arbitrary family of automorphisms on the multiplicity spaces. -/
abbrev Family (t : Normal C) := ∀ n : ℕ, Mult t n ≃ₗ[ℂ] Mult t n

def tensorAction (g : Family t) (l : ℕ) : Total t l ≃ₗ[ℂ] Total t l :=
  LinearEquiv.piCongrRight fun i ↦ TensorProduct.congr (g i.val) (LinearEquiv.refl ℂ _)

omit [FiniteDimensional ℂ V] in
theorem tensorAction_single (g : Family t) (i : Fin l) (f : Mult t i.val) (u : Std i.val) :
    tensorAction g l (Pi.single i (f ⊗ₜ[ℂ] u)) = Pi.single i (g i.val f ⊗ₜ[ℂ] u) := by
  funext j
  rw [tensorAction,LinearEquiv.piCongrRight_apply]
  by_cases he : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,TensorProduct.congr_tmul]
    rfl
  rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne he,map_zero]

def Acts (a : V ≃ₗ[ℂ] V) (g : Family t) : Prop :=
  ∀ n : ℕ, ∀ f : Mult t n, ∀ u : Std n, a (f.val u) = (g n f).val u

include hs in
theorem acts_surjective (g : Family t) : ∃ a, Acts a g := by
  obtain ⟨k,hk⟩ := t.raising
  obtain ⟨e,he,_⟩ := equation_9_6 hs hk
  let a := (e.symm.trans (tensorAction g k)).trans e
  refine ⟨a,fun n f u ↦ ?_⟩
  by_cases hn : n < k
  · let i : Fin k := ⟨n,hn⟩
    rw [← he i f u]
    change e (tensorAction g k (e.symm (e _))) = _
    rw [e.symm_apply_apply,tensorAction_single,he]
  · have := vanishing hk (Nat.le_of_not_gt hn)
    have hz (r : Mult t n) : r.val u = 0 :=
      congrArg (fun y ↦ y.val u) (Subsingleton.elim r 0)
    rw [hz,hz,map_zero]


include hs in
theorem Acts.unique {g : Family t} {a b : V ≃ₗ[ℂ] V} (h : Acts a g) (k : Acts b g) :
    a = b := by
  apply LinearEquiv.ext
  apply induction hs t (P := fun x ↦ a x = b x)
  · exact fun n f u ↦ (h n f u).trans (k n f u).symm
  · rw [map_zero,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]

end St

end BMSZ.Cayley
