import CombUnipotent.Annihilator.TraceFlag
import CombUnipotent.Annihilator.Characters

/-!
# Counting (3.1) on an arbitrary finite weight flag

Separate a point of a finite collection of weights by a product of
affine functions. Lifting the factors one at a time avoids any
commutativity assumption on the lifts in the enveloping algebra.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

/-- An algebra of functions containing constants and separating points
contains the indicator of each point on every finite test set. -/
theorem finite_test {I : Type} (p : (I → ℂ) → Prop)
    (hc : ∀ c, p (fun _ ↦ c))
    (ha : ∀ f g, p f → p g → p (fun i ↦ f i + g i))
    (hm : ∀ f g, p f → p g → p (fun i ↦ f i * g i))
    (hs : ∀ a b : I, a ≠ b → ∃ f, p f ∧ f a ≠ f b)
    (a : I) (s : Finset I) :
    ∃ f, p f ∧ f a = 1 ∧ ∀ x ∈ s, f x = if x = a then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,hc 1,rfl,by simp⟩
  | @insert b s _ ih =>
    obtain ⟨g,hg,ha',h⟩ := ih
    by_cases hb : a = b
    · subst b
      exact ⟨g,hg,ha',by simpa [ha'] using h⟩
    obtain ⟨k,hk,e⟩ := hs a b hb
    have ne := sub_ne_zero.mpr e
    refine ⟨_,hm _ _ hg (hm _ _ (ha _ _ hk (hc (-k b))) (hc (k a-k b)⁻¹)),?_,?_⟩
    · simp [ha',← sub_eq_add_neg,ne]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · simp [Ne.symm hb]
    rw [h x hx]
    split
    · next hxa => simp [hxa,← sub_eq_add_neg,ne]
    simp

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {M : Fibre D.U} {n : ℕ} {b : Basis (Fin n) ℂ M.V}
    {w : Fin n → B.Weight} {u : B.Weight ≃ₗ[ℂ] B.Weight} {l : List D.U}

def PairTest (M : Fibre D.U) (b : Basis (Fin n) ℂ M.V) (w : Fin n → B.Weight)
    (u : B.Weight ≃ₗ[ℂ] B.Weight) (l : List D.U) (f : B.Weight → ℂ) : Prop :=
  ∃ x y, AdSteps l x y ∧ Triangular b (M.d x) (fun i ↦ f (w i)) ∧
    Triangular b (M.d y) (fun i ↦ f (u (w i)))

namespace PairTest

theorem scalar (c : ℂ) : PairTest M b w u l (fun _ ↦ c) := by
  refine ⟨_,_,AdSteps.scalar l c,?_,?_⟩ <;>
    rw [AlgHom.commutes] <;> exact Triangular.scalar _ _

theorem add (f g) (a : PairTest M b w u l f) (d : PairTest M b w u l g) :
    PairTest M b w u l (fun i ↦ f i + g i) := by
  obtain ⟨_,_,p,h,k⟩ := a
  obtain ⟨_,_,q,h',k'⟩ := d
  exact ⟨_,_,p.add q,by rw [map_add]; exact h.add h',by rw [map_add]; exact k.add k'⟩

theorem mul (f g) (a : PairTest M b w u l f) (d : PairTest M b w u l g) :
    PairTest M b w u l (fun i ↦ f i * g i) := by
  obtain ⟨_,_,p,h,k⟩ := a
  obtain ⟨_,_,q,h',k'⟩ := d
  exact ⟨_,_,p.mul q,by rw [map_mul]; exact h.mul h',by rw [map_mul]; exact k.mul k'⟩

theorem same (sep : ∀ a d, a ≠ d → ∃ f, PairTest M b w u l f ∧ f a ≠ f d) :
    (Finset.univ.val.map w).map u = Finset.univ.val.map w := by
  apply multiset_tests
  intro a
  obtain ⟨f,⟨x,y,p,h,k⟩,_,hf⟩ := finite_test (PairTest M b w u l)
    scalar add mul sep a (((Finset.univ.val.map w).map u).toFinset ∪
      (Finset.univ.val.map w).toFinset)
  refine ⟨f,hf,?_⟩
  simpa only [Finset.sum,Multiset.map_map,Function.comp_def] using
    k.trace.symm.trans ((p.trace M).trans h.trace)

end PairTest

namespace Flag.Roots

theorem reflect_weights {s : Multiset Q.Q} (h : WeightsOf (B := B) Q.Q M s)
    (α : R.positive) :
    (s.map Subtype.val).map (R.reflect α) = s.map Subtype.val := by
  obtain ⟨n,b,v,rfl,hv⟩ := h
  let w := fun j ↦ (v j).val
  have htri (H : B.h) : Triangular b (M.d (D.gen H.val)) (fun i ↦ w i H) := hv H
  obtain ⟨l,hl⟩ := R.reflection_paths α
  rw [Multiset.map_map Subtype.val v]
  apply PairTest.same (M := M) (b := b) (w := w) (u := R.reflect α) (l := l)
  intro a d hne
  obtain ⟨H,e⟩ : ∃ H, a H ≠ d H := by
    by_contra! hg
    exact hne (LinearMap.ext hg)
  refine ⟨fun z ↦ z H,⟨_,_,hl H,htri H,?_⟩,e⟩
  simp_rw [dual_eval]
  exact htri _

theorem weyl_weights {s : Multiset Q.Q} (h : WeightsOf (B := B) Q.Q M s) (g : R.weyl) :
    s.map (Q.linear g) = s := by
  let t := s.map Subtype.val
  let p := fun u : B.Weight ≃ₗ[ℂ] B.Weight ↦ t.map u = t
  have comp (u v) (hu : p u) (hv : p v) : p (u*v) := by
    have e : (t.map v).map u = t := by rw [hv,hu]
    rw [Multiset.map_map] at e
    exact e
  have hg : p g.val ∧ p g.val⁻¹ := by
    refine Subgroup.closure_induction (motive := fun u _ ↦ p u ∧ p u⁻¹)
      ?_ ?_ ?_ ?_ g.prop
    · rintro _ ⟨α,rfl⟩
      exact ⟨reflect_weights (Q := Q) h α,reflect_weights (Q := Q) h α⟩
    · have e : p 1 := Multiset.map_id t
      exact ⟨e,by rw [inv_one]; exact e⟩
    · intro u v _ _ hu hv
      rw [mul_inv_rev]
      exact ⟨comp _ _ hu.1 hv.1,comp _ _ hv.2 hu.2⟩
    · intro u _ hu
      rw [inv_inv]
      exact hu.symm
  apply Multiset.map_injective (Subtype.val_injective (p := fun x ↦ x ∈ Q.Q))
  rw [Multiset.map_map]
  have he : (s.map Subtype.val).map g.val = s.map Subtype.val := hg.1
  rw [Multiset.map_map] at he
  exact he

end Flag.Roots

theorem Tensors.invariantCharacters (T : Tensors Q) : InvariantCharacters T :=
  fun g f ↦ Flag.Roots.weyl_weights (Q := Q) (T.valid f) g

end BMSZ.Counting.Continuation.AV
