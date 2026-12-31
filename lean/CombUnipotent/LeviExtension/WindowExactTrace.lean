import CombUnipotent.LeviExtension.WindowExactExact
import CombUnipotent.LeviExtension.WindowExactIntertwine
import CombUnipotent.LeviExtension.WindowSeriesTrace

/-! # Prove additivity of the compressed trace in an exact sequence with compatible projections -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)
    {W J : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]
    (d : J →ₗ[ℂ] W) (s : W →ₗ[ℂ] J) (q : V →ₗ[ℂ] W)
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ J]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Prove additivity of the compressed trace in an exact sequence with compatible projections. -/
theorem window_exact_trace
    (hb : ∀ x, p (b x) = x) (hc : ∀ x, r (c x) = x) (hd : ∀ x, s (d x) = x)
    (hi : ∀ x, i (b (p x)) = c (r (i x))) (hq : ∀ x, q (c (r x)) = d (s (q x)))
    (he : LinearMap.ker q = LinearMap.range i) (hin : Function.Injective i) (hon : Function.Surjective q)
    (f : Module.End ℂ U) (g : Module.End ℂ V) (k : Module.End ℂ W)
    (hl : ∀ x, g (i x) = i (f x)) (hr : ∀ x, k (q x) = q (g x)) :
    LinearMap.trace ℂ F (r.comp (g.comp c)) =
      LinearMap.trace ℂ E (p.comp (f.comp b)) + LinearMap.trace ℂ J (s.comp (k.comp d)) := by
  obtain ⟨h1, h2, h3⟩ := window_exact_exact b p c r i d s q hb hc hd hi hq he hin hon
  apply window_series_trace (r.comp (i.comp b)) (s.comp (q.comp c)) (p.comp (f.comp b)) (r.comp (g.comp c)) (s.comp (k.comp d)) h1 h2 h3
  · exact window_exact_intertwine b p c r i hb hc hi f g hl
  · exact (window_exact_intertwine c r d s q hc hd hq g k hr).symm

end BMSZ.Theory.LeviExtension.CompactBase
