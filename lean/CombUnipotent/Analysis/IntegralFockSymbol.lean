import CombUnipotent.Analysis.IntegralFockPair

/-! # Source and target symbols on the associated graded map -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι : Type*} [Algebra (Poly W) (Pol ι)] {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y}

theorem by_terms {P : Pol ι → F.Gr → Prop}
    (hz : ∀ x, P 0 x) (ha : ∀ p r x, P p x → P r x → P (p+r) x)
    (hz' : ∀ p, P p 0) (ha' : ∀ p x y, P p x → P p y → P p (x+y))
    (h : ∀ d (p : Slot ι d) n (x : F.space n), P p.val (F.term n x)) :
    ∀ p x, P p x := by
  intro p x
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  obtain ⟨n,hn⟩ := z.property.2
  rw [← decompose p,F.expand z n hn]
  apply Finset.sum_induction (fun d ↦ (part d p).val) (fun r ↦ P r _) (fun u v ↦ ha u v _) (hz _)
  intro d _
  apply Finset.sum_induction _ _ (ha' _) (hz' _)
  intro m _
  exact h d _ m _

theorem congr_term {l m n : ℕ} (x : T.space l) (y : T.space m)
    (hl : l = n+1) (hm : m = n+1) (h : x.val - y.val ∈ T.space n) :
    T.term l x = T.term m y := by
  subst l m
  rw [← sub_eq_zero,← map_sub]
  exact T.term_zero n _ h

/-- The source relation on the quotient. With the source acting on
the second tensor factor, the minus sign in the diagonal Lie relation
cancels the negative leading term of the oscillator operator. -/
def Source [Algebra (Poly V) (Pol ι)] (F : Layers V X) (q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y) : Prop :=
  ∀ (a : Coordinate V) d (p : Slot ι d) m (x : F.space m),
    q (MvPolynomial.X (R := ℂ) a • p.val) x.val - q p.val (F.act a x.val) ∈ level F q (d/2+m)

namespace Raising
variable (B : Raising F q W)

theorem target (i : Coordinate W) :
    ∀ p z, B.pair (MvPolynomial.X (R := ℂ) i • p) z = B.layers.symbol i (B.pair p z) := by
  apply by_terms
  · simp
  · intro p r x hp hr
    rw [smul_add,map_add,LinearMap.add_apply,hp,hr,map_add,LinearMap.add_apply,map_add]
  · simp
  · intro p x y hx hy
    rw [map_add,hx,hy,map_add,map_add]
  intro d p m x
  change B.pair (raiseSlot B.moment i p).val (F.term m x) = _
  rw [B.pair_term,B.pair_term,← B.layers.X_smul,← B.layers.term_act]
  exact congr_term _ _ (show (d+2)/2+m = (d/2+m)+1 by omega) rfl
    ((Submodule.neg_mem_iff _).mp (by rw [neg_sub]; exact B.top i d p m x))

variable [Algebra (Poly V) (Pol ι)]

theorem source (h : MomentAction V ι) (hs : Source F q) (i : Coordinate V) :
    ∀ p z, B.pair (MvPolynomial.X (R := ℂ) i • p) z = B.pair p (F.symbol i z) := by
  apply by_terms
  · simp
  · intro p r x hp hr
    rw [smul_add,map_add,LinearMap.add_apply,hp,hr,map_add,LinearMap.add_apply]
  · simp
  · intro p x y hx hy
    rw [map_add,hx,hy,map_add,map_add]
  intro d p m x
  change B.pair (raiseSlot h i p).val (F.term m x) = _
  rw [← F.X_smul,← F.term_act,B.pair_term,B.pair_term]
  exact congr_term _ _ (show (d+2)/2+m = (d/2+m)+1 by omega)
    (show d/2+(m+1) = (d/2+m)+1 by omega) (hs i d p m x)

def balanced (h : MomentAction V ι) (hs : Source F q) : Balanced F B.layers (Pol ι) :=
  ⟨B.pair,h.scalar_smul,B.moment.scalar_smul,B.source h hs,B.target⟩

end Raising
end BMSZ.Analysis.SectionTen.Moment.Fock
