import CombUnipotent.Cartans.RealParameterProjection

/-! # Wall crossing transports primitive ideals -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module

variable {R I K V W : Type} [Ring R] [Algebra ℂ R]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The finite-length tensor product and the regular character identity at one wall. -/
structure Cross {ι : Type} [Fintype ι] [DecidableEq ι]
    (Δ : R →ₐ[ℂ] Matrix ι ι R) (M : Fibre R) (A : I → Fibre R)
    (b : Basis I ℂ V) (x : V) (i : I) where
  T : Fibre R
  tensor : Fibre.Tensor Δ M T
  E : Type
  other : E → Fibre R
  separates : ∀ e j, Separated (other e) (A j)
  factors : List (I ⊕ E)
  series : Series T (Sum.elim A other) ⊤ factors
  vogan : Vogan b x i (project factors)

/-- The translated annihilators at the wall agree by Vog79b. The two Vogan
identities are imposed only when the corresponding singular value is nonzero. -/
structure AtWall (R : Type) [Ring R] [Algebra ℂ R] (a : I → K)
    (b : Basis I ℂ V) (c : Basis K ℂ W) (u : V →ₗ[ℂ] V) (v : W →ₗ[ℂ] W) where
  A : I → Fibre R
  B : K → Fibre R
  regular (i : I) : (A i).ann = (B (a i)).ann
  simple (k : K) : (B k).Simple
  X : I → Fibre R
  Y : K → Fibre R
  translated (i : I) : (X i).ann = (Y (a i)).ann
  ι : Type
  [finite : Fintype ι]
  [decide : DecidableEq ι]
  Δ : R →ₐ[ℂ] Matrix ι ι R
  neg (i : I) : Subsingleton (X i).V → u (b i) = -b i
  realFormula (i : I) : Nontrivial (X i).V → Cross Δ (X i) A b (u (b i)) i
  highFormula (k : K) : Nontrivial (Y k).V → Cross Δ (Y k) B c (v (c k)) k

attribute [instance] AtWall.finite AtWall.decide

theorem nonzero_of_ann {X Y : Fibre R} (h : X.ann = Y.ann) (s : Nontrivial X.V) :
    Nontrivial Y.V := by
  rcases subsingleton_or_nontrivial Y.V with hY | hY
  · obtain ⟨x,hx⟩ := exists_ne (0 : X.V)
    have hy : (1 : R) ∈ X.ann := by
      rw [h]
      exact mem.mpr fun _ ↦ Subsingleton.elim _ _
    have he := mem.mp hy x
    rw [map_one] at he
    exact (hx he).elim
  · exact hY

namespace AtWall

variable {a : I → K} {b : Basis I ℂ V} {c : Basis K ℂ W}
  {u : V →ₗ[ℂ] V} {v : W →ₗ[ℂ] W} (D : AtWall R a b c u v)

theorem transfer {i j : I} (he : b.repr (u (b i)) j ≠ 0) :
    j = i ∨ ∃ k, c.repr (v (c (a i))) k ≠ 0 ∧ (D.B k).ann ≤ (D.B (a j)).ann := by
  rcases subsingleton_or_nontrivial (D.X i).V with hs | hs
  · left
    by_contra h
    apply he
    simp [D.neg i hs, Ne.symm h]
  · right
    let l := D.realFormula i hs
    let m := D.highFormula (a i) (nonzero_of_ann (D.translated i) hs)
    obtain ⟨k,hk,hle⟩ := tensor_transfer l.tensor m.tensor (D.translated i)
      l.series m.series ((l.vogan.support j).mp he) (D.regular j) (D.simple _) (fun e ↦
        m.separates e _)
    exact ⟨k,(m.vogan.support k).mpr hk,hle⟩

/-- Left closure via Lemma 3.19 and right closure directly on the highest weight basis. -/
def Closed (S : Set K) : Prop :=
  (∀ k ∈ S, ∀ l, (D.B k).ann ≤ (D.B l).ann → l ∈ S) ∧
  ∀ k ∈ S, ∀ l, c.repr (v (c k)) l ≠ 0 → l ∈ S

theorem closed {S : Set K} (h : D.Closed S) {i j : I} (hi : a i ∈ S)
    (he : b.repr (u (b i)) j ≠ 0) : a j ∈ S := by
  rcases D.transfer he with rfl | ⟨k,hk,hle⟩
  · exact hi
  · exact h.1 k (h.2 _ hi k hk) _ hle

end AtWall

end BMSZ.Counting.Continuation.Wall
