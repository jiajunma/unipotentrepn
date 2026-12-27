import CombUnipotent.MYD.MixedACFlag
import CombUnipotent.Construction.Exhaustion

/-!
# Mixed quaternionic parameters and wavefront supports

A wavefront set is used only through its nonempty top-dimensional support.
Throughout this file, the residual orbit is read from a real matrix with a
flag as in (2.11). No equivariant parabolic induction on marks is assumed.
-/

noncomputable section

namespace BMSZ.Construction.MixedAC
open DualPart Orbit Counting Orbit.SYD
open Analysis (Kind)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {xs : DualPart} {s : Kind} {z : Signs}

/-- The GL(H) parameter, if present, is unique. -/
theorem star_gl (h : DualOrbit xs (root s)) (hq : quaternionic s) :
    Subsingleton (Bad.PAP (badDiagram h) s) := by
  unfold Bad.PAP
  simp only [Bad.free,hq,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  infer_instance

/-- Drop the unique bad factor and take the actual good signed orbit.
In the non-fitting case the source of the embedding is empty. -/
def residualEmbedding (h : DualOrbit xs (root s)) (hq : quaternionic s) (z : Signs) :
    Induced h z ↪ ↥(Quaternionic.Fibre s (goodBV xs s) (reduced xs s z)) := by
  unfold Induced
  split
  · refine ⟨fun t ↦ starEquiv h.good hq _ t.2,?_⟩
    intro a b he
    exact Prod.ext ((star_gl h hq).elim _ _) ((starEquiv h.good hq _).injective he)
  · exact ⟨Empty.elim,fun t ↦ t.elim⟩

/-- All mixed BV matrices whose middle quotient gives the prescribed
residual label. Membership is witnessed by a real isotropic flag. -/
def locus (C : ClassicalSpace V) (h : DualOrbit xs (root s)) (hq : quaternionic s)
    (t : Induced h z) : Set (Matrices C xs s) :=
  {T | FromResidual xs s T (residualEmbedding h hq z t).val}

theorem locus_disjoint (h : DualOrbit xs (root s)) (hq : quaternionic s)
    {t u : Induced h z} (hne : t ≠ u) :
    Disjoint (locus C h hq t) (locus C h hq u) :=
  disjoint h (fun he ↦ hne ((residualEmbedding h hq z).injective (Subtype.ext he)))

/-- Any nonempty choices inside these loci distinguish the parameters. -/
theorem support_injective (h : DualOrbit xs (root s)) (hq : quaternionic s)
    (W : Induced h z → Set (Matrices C xs s)) (hne : ∀ t, (W t).Nonempty)
    (hs : ∀ t, W t ⊆ locus C h hq t) : Function.Injective W := by
  intro t u he
  obtain ⟨T,hT⟩ := hne t
  by_contra htu
  exact Set.disjoint_left.mp (locus_disjoint h hq htu) (hs t hT) (hs u (he ▸ hT))

/-- External inputs for the packet are the parametrization (surjectivity
suffices), nonvanishing of the wavefront support and the support inclusion
of Appendix A. Equal associated cycles have equal wavefront support. -/
theorem star_packet {U A : Type*} (h : DualOrbit xs (root s)) (hq : quaternionic s)
    (f : Induced h z → U) (hf : Function.Surjective f)
    (W : U → Set (Matrices C xs s)) (hne : ∀ u, (W u).Nonempty)
    (hs : ∀ t, W (f t) ⊆ locus C h hq t)
    (ac : U → A) (ha : ∀ u v, ac u = ac v → W u = W v) :
    Function.Injective W ∧ Function.Injective ac := by
  have hi : Function.Injective W := by
    intro u v
    obtain ⟨t,rfl⟩ := hf u
    obtain ⟨r,rfl⟩ := hf v
    exact fun he ↦ congrArg f (support_injective h hq (W ∘ f) (fun x ↦ hne _) hs he)
  exact ⟨hi,fun x y he ↦ hi (ha x y he)⟩

end BMSZ.Construction.MixedAC
