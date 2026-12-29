import CombUnipotent.Orbit.Eigenflag.GraphOriginCharacter

/-! # The chart ring isomorphism respects the point ideal and all base functions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}


open MvPolynomial

variable {τ σ ι : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)}
  {y : ChartSpace C P}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

/-- The chart isomorphism identifies the point ideal and preserves
the class of every base polynomial in graph coordinates. -/
theorem based_graph_equiv [Finite σ] [Finite τ] [Finite ι]
    (ht : T ∈ C.g) (hP : admissible C T xs k P)
    (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)) (h : quotient_section P r)
    (hl : separates_plane P L) (hr : ∀ i x, L i (r x) = 0)
    (hp : plane_line P (d.symm z)) (he : d.symm z L = 1)
    {χ : flag_ring T xs b d L →ₐ[ℂ] ℂ}
    (hχ : ∀ f, χ (Ideal.Quotient.mk _ f) = cone_eval (aeval (b 0)) z f) :
    ∃ u : flag_ring T xs b d L ≃ₐ[ℂ] graph_ring e T xs k h,
      RingHom.ker χ.toRingHom =
        (variable_ideal (chart_equations e T xs k h)).comap u.toAlgHom.toRingHom ∧
      ∀ (f : MvPolynomial τ ℂ) (q : MvPolynomial ι ℂ),
        (∀ y, aeval (e y) q = aeval (b (graph_base C P y)) f) →
        u (base_to_slice T xs b d L f) = Ideal.Quotient.mk _ q := by
  obtain ⟨v,hv,hv'⟩ := hl.frame hp.1
  obtain ⟨u,hu⟩ := graph_ring_equiv T xs b d e h hl hp.1 hr hv hv'
  obtain ⟨ψ,hψ,hev⟩ := graph_origin_of_flag e h ht hP
  refine ⟨u,?_,?_⟩
  · have hz := graph_forward_zero (b := b) h hr hv hv' hp he
    have hzero : d (graph_tensor h v 0) = z := congrArg Prod.snd hz
    rw [hψ]
    apply Ideal.ext
    intro a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,hq,hq'⟩ := hu f
    change χ (Ideal.Quotient.mk _ f) = 0 ↔ ψ (u (Ideal.Quotient.mk _ f)) = 0
    rw [hχ,hq,hev,hq',map_zero (graph_base C P),Prod.snd_zero,Prod.snd_zero,hzero]
  · intro f q hq
    obtain ⟨p,hp,hp'⟩ := hu (MvPolynomial.C f)
    refine hp.trans (Ideal.Quotient.eq.mpr ?_)
    apply (mem_graph_ideal e T xs k h _).mpr
    intro y
    rw [map_sub,hp',cone_eval_C,hq,sub_self]

end BMSZ.Orbit.Eigenflag
