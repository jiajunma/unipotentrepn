import CombUnipotent.Orbit.Eigenflag.AdicSurjection
import CombUnipotent.Orbit.Eigenflag.KernelChain

/-! # Formal coordinates detected on dual-number points -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

/-- The formal inverse test at a rational point. -/
theorem endomorphism_inverse [IsNoetherianRing A] {q : A →ₐ[K] K}
    [IsAdicComplete (RingHom.ker q.toRingHom) A] {u : A →ₐ[K] A}
    (hq : q.comp u = q) (h : tangent_injective q u) : Function.Bijective u := by
  have : IsPrecomplete (RingHom.ker (q.comp u).toRingHom) A := by rw [hq]; infer_instance
  exact ⟨noetherian_inverse _ h.surjective,h.surjective⟩

/-- The coordinate map from the proposed power series ring is
an isomorphism if it passes the tangent test and has a return
map passing the same test on the composite. -/
theorem coordinate_isomorphism [IsNoetherianRing A] [IsNoetherianRing B]
    {q : A →ₐ[K] K} [IsAdicComplete (RingHom.ker q.toRingHom) A]
    [IsAdicComplete (RingHom.ker p.toRingHom) B] {g : B →ₐ[K] A}
    (hf : p.comp f = q) (hg : q.comp g = p)
    (h : tangent_injective p f) (h' : tangent_injective q (g.comp f)) :
    ∃ e : A ≃ₐ[K] B, e.toAlgHom = f := by
  have : IsPrecomplete (RingHom.ker (p.comp f).toRingHom) A := by rw [hf]; infer_instance
  have hb := endomorphism_inverse (by rw [← AlgHom.comp_assoc,hg,hf]) h'
  exact ⟨AlgEquiv.ofBijective f ⟨fun _ _ he ↦ hb.1 (congrArg g he),h.surjective⟩,rfl⟩

end BMSZ.Orbit.Eigenflag
