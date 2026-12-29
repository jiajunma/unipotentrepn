import CombUnipotent.Orbit.Eigenflag.CompletedInclusion
import CombUnipotent.Orbit.Eigenflag.FiniteFibreCompletion

/-! # The image embeds into the product of the completed local rings -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {I : Ideal A}
  {ι : Type*} {x : ι → A →ₐ[k] k}

variable {B : Type} [CommRing B] [Algebra k B]

/-- A finite inclusion, bijective away from the scalar, embeds
the completed image into the product over the geometric fibre.
A common power of the original scalar clears the cokernel. -/
theorem completed_image [IsAlgClosed k] [Algebra.FiniteType k B]
    [Algebra.FiniteType k A] [Finite ι] (f : B →ₐ[k] A) (p : B →ₐ[k] k)
    (hf : f.toRingHom.Finite) (hi : Function.Injective f)
    {s : B} (hs : Function.Surjective (Localization.awayMap f.toRingHom s))
    (hd : Function.Injective x) (hx : ∀ y : A →ₐ[k] k, y.comp f = p ↔ ∃ i, x i = y) :
    ∃ u : AdicCompletion (RingHom.ker p.toRingHom) B →ₐ[k]
        ∀ i, AdicCompletion (RingHom.ker (x i).toRingHom) A,
      (∀ b i, u (of _ _ b) i = of _ _ (f b)) ∧ Function.Injective u ∧
      (∃ n, power_bound u.toRingHom (of _ _ s) n) ∧
      Function.Bijective (Localization.awayMap u.toRingHom (of _ _ s)) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨v,hv,hv',n,hn⟩ := completed_inclusion (RingHom.ker p.toRingHom) hf hi hs
  obtain ⟨g,hg⟩ := finite_fibre_completion f p hd hx
  have hu := g.injective.comp hv'
  have he := hn.transport g.toRingEquiv
  refine ⟨g.toAlgHom.comp v,?_,hu,⟨n,he⟩,he.bijective_away hu⟩
  intro b i
  change g (v.toRingHom (of _ _ b)) i = _
  rw [hv.of,hg]
  rfl

end BMSZ.Orbit.Eigenflag
