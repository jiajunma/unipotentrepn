import CombUnipotent.MYD.MixedACM
import CombUnipotent.MYD.MixedACFlag

/-!
# Metaplectic support transfer without the column bound (9.34)

For a multiorbit residual cycle, containment in the union of inducing
loci need not determine all its terms. We require every residual
summand to occur in the wavefront support.
-/

noncomputable section
namespace BMSZ.Construction.MixedAC
open DualPart Orbit Orbit.SYD Counting
open Analysis (Kind)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {xs : DualPart} {s : Kind}

/-- A flag of the prescribed type for every top-dimensional point and
at least one such point for every residual signed orbit. -/
structure Covers (W : Set (Matrices C xs s)) (L : Cycle) : Prop where
  upper : ∀ T ∈ W, ∃ y ∈ L.support, FromResidual xs s T (Finsupp.single y 1)
  lower : ∀ y ∈ L.support, ∃ T ∈ W, FromResidual xs s T (Finsupp.single y 1)

/-- Recover all residual signed orbits from a top-dimensional support. -/
theorem Covers.recover_support {W : Set (Matrices C xs s)} {L : Cycle}
    (hw : Covers W L) (h : DualOrbit xs (root s)) :
    {y : Point | ∃ T ∈ W, recover h T = Finsupp.single y 1} = ↑L.support := by
  ext y
  constructor
  · rintro ⟨T,hT,he⟩
    obtain ⟨x,hx,ht⟩ := hw.upper T hT
    have hu := he.symm.trans ((fromResidual_iff h T _).mp ht)
    by_cases hy : y = x
    · exact hy.symm ▸ hx
    have hf := DFunLike.congr_fun hu y
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hy] at hf
    exact one_ne_zero hf |>.elim
  · intro hy
    obtain ⟨T,hT,he⟩ := hw.lower y hy
    exact ⟨T,hT,(fromResidual_iff h T _).mp he⟩

namespace Metaplectic
variable {d k : ℕ}

/-- In the full orbit of this mixed family, every inducing residual
diagram is recovered from a real matrix without using (9.38). -/
theorem support_recover (h : Valid d k) {t u : Residual d}
    {W : Set (Matrices C (dual d k) .M)}
    (ht : Covers W (weak h.good (eqPair d) t)) (hu : Covers W (weak h.good (eqPair d) u)) :
    t = u :=
  support_injective h.good (eqPair d) (Finset.coe_injective
    ((ht.recover_support h.orbit).symm.trans (hu.recover_support h.orbit)))

/-- Conditional packet result for every odd k, including k < d.
Only nonempty coverage and inclusion for top-dimensional support are used. -/
theorem packet_of_flags {U A : Type*} (h : Valid d k)
    (f : GLParam h × Residual d → U) (hf : Function.Surjective f)
    (ac : U → A) (W : U → Set (Matrices C (dual d k) .M))
    (hw : ∀ a t, Covers (W (f (a,t))) (weak h.good (eqPair d) t))
    (ha : ∀ x y, ac x = ac y → W x = W y)
    (central : U → ℂ) (hc : ∀ x y, ac x = ac y → central x = central y)
    (c : Residual d → ℂ) (hn : ∀ t, c t ≠ 0)
    (ht : ∀ a t, central (f (a,t)) = c t * atMinusOne h a) :
    Function.Injective ac := by
  intro x y he
  obtain ⟨⟨a,t⟩,rfl⟩ := hf x
  obtain ⟨⟨b,u⟩,rfl⟩ := hf y
  have hu : t = u := support_recover h (hw a t) (by rw [ha _ _ he]; exact hw b u)
  subst u
  have hb := (ht a t).symm.trans ((hc _ _ he).trans (ht b t))
  exact congrArg f (Prod.ext (atMinusOne_injective h (mul_left_cancel₀ (hn t) hb)) rfl)

end Metaplectic
end BMSZ.Construction.MixedAC
