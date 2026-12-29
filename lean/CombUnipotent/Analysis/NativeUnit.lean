import CombUnipotent.Analysis.NativeDescent
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryTensor

/-!
# The scalar lift in the reverse order of integration

The identification includes both radicals, every translated coefficient and
both actions. Hence it preserves exactly the orders in Definition 6.5.
-/

noncomputable section
namespace BMSZ.Analysis.QuotientDual

variable {G E F V W : Type*} [Group G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : G →* (E →L[ℂ] E)} {π' : G →* (F →L[ℂ] F)}
  {σ : G →* (V →L[ℂ] V)} {σ' : G →* (W →L[ℂ] W)}
  {J : Pairing E V} {L : Pairing F W}

/-- Paired equivalences preserve the entire family of matrix coefficients. -/
structure PairedEquiv (π : G →* (E →L[ℂ] E)) (σ : G →* (V →L[ℂ] V)) (J : Pairing E V)
    (π' : G →* (F →L[ℂ] F)) (σ' : G →* (W →L[ℂ] W)) (L : Pairing F W) where
  left : E ≃L[ℂ] F
  right : V ≃L[ℂ] W
  value : ∀ x y, L (left x) (right y) = J x y
  act : ∀ g x, left (π g x) = π' g (left x)
  dual : ∀ g y, right (σ g y) = σ' g (right y)

namespace PairedEquiv
variable (e : PairedEquiv π σ J π' σ' L)

def symm : PairedEquiv π' σ' L π σ J where
  left := e.left.symm
  right := e.right.symm
  value x y := by rw [← e.value]; simp
  act g x := by apply e.left.injective; simp [e.act]
  dual g y := by apply e.right.injective; simp [e.dual]

theorem coeff (g x y) : L (π' g (e.left x)) (e.right y) = J (π g x) y := by
  rw [← e.act, e.value]

variable {n : ℕ} {t : G → Coord n} {α : Type*} {d : RadialPolynomial.Geometry t α}
  {c η : ℝ} {Ξ : Coord n → ℝ}

include e

theorem pull_bound (h : Bounded d c η Ξ π' L) : Bounded d c η Ξ π J := by
  obtain ⟨f,p,q,hf,hg,hp,hq,hb⟩ := h
  refine ⟨f, p.comp e.left.toLinearEquiv.toLinearMap, q.comp e.right.toLinearEquiv.toLinearMap,
    hf, hg, hp.comp e.left.continuous, hq.comp e.right.continuous, fun g x y ↦ ?_⟩
  rw [← e.coeff]
  exact hb g _ _

theorem bounded : Bounded d c η Ξ π J ↔ Bounded d c η Ξ π' L :=
  ⟨e.symm.pull_bound, e.pull_bound⟩

end PairedEquiv

/-- An identity of coefficients on representatives determines both intertwiners. -/
theorem pair_quotients {P : Pairing E V} {Q : Pairing F W}
    {a : G →* ((E ⧸ P.ker) →L[ℂ] (E ⧸ P.ker))}
    {b : G →* ((V ⧸ P.flip.ker) →L[ℂ] (V ⧸ P.flip.ker))}
    {a' : G →* ((F ⧸ Q.ker) →L[ℂ] (F ⧸ Q.ker))}
    {b' : G →* ((W ⧸ Q.flip.ker) →L[ℂ] (W ⧸ Q.flip.ker))}
    (h : Paired a b (Pairing.reduce P)) (k : Paired a' b' (Pairing.reduce Q))
    (hc : Continuous fun z : F × W ↦ Q z.1 z.2)
    (X : E ≃L[ℂ] F) (Y : V ≃L[ℂ] W)
    (he : ∀ g x y, Pairing.reduce P (a g (P.ker.mkQ x)) (P.flip.ker.mkQ y) =
      Pairing.reduce Q (a' g (Q.ker.mkQ (X x))) (Q.flip.ker.mkQ (Y y))) :
    ∃ e : PairedEquiv a b (Pairing.reduce P) a' b' (Pairing.reduce Q),
      (∀ x, e.left (P.ker.mkQ x) = Q.ker.mkQ (X x)) ∧
      ∀ y, e.right (P.flip.ker.mkQ y) = Q.flip.ker.mkQ (Y y) := by
  have h₀ (x y) : P x y = Q (X x) (Y y) := by
    have ht := he 1 x y
    rw [map_one, map_one] at ht
    exact ht
  obtain ⟨f,hf⟩ := pulled_quotient (S := P) (T := Q)
    (L := X.toContinuousLinearMap) (R := Y.toContinuousLinearMap) h₀
    Y.surjective.denseRange hc X.isOpenMap X.surjective
  obtain ⟨j,hj⟩ := pulled_quotient (S := P.flip) (T := Q.flip)
    (L := Y.toContinuousLinearMap) (R := X.toContinuousLinearMap) (fun y x ↦ h₀ x y)
    X.surjective.denseRange (hc.comp continuous_swap) Y.isOpenMap Y.surjective
  have hv (x y) : Pairing.reduce Q (f x) (j y) = Pairing.reduce P x y := by
    obtain ⟨x,rfl⟩ := P.ker.mkQ_surjective x
    obtain ⟨y,rfl⟩ := P.flip.ker.mkQ_surjective y
    rw [hf,hj]
    exact (h₀ x y).symm
  have ha (g x) : f (a g x) = a' g (f x) := by
    apply sub_eq_zero.mp
    apply k.left
    intro y
    obtain ⟨y,rfl⟩ := j.surjective y
    obtain ⟨x,rfl⟩ := P.ker.mkQ_surjective x
    obtain ⟨y,rfl⟩ := P.flip.ker.mkQ_surjective y
    rw [map_sub, LinearMap.sub_apply, hv, hf, hj, sub_eq_zero]
    exact he g x y
  refine ⟨⟨f,j,hv,ha,?_⟩,hf,hj⟩
  intro g y
  apply k.ext
  intro x
  obtain ⟨x,rfl⟩ := f.surjective x
  rw [hv, h.adjoint, k.adjoint, ← ha, hv]

end BMSZ.Analysis.QuotientDual
