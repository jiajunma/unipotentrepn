import CombUnipotent.AC.RelativeDivision
import CombUnipotent.AC.ShiftDenominators

/-! # The extra kernel on symbols of an image quotient -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

variable {a : G → End k U} {b : G → End k V} {X : I → End k U} {D : I → End k V}
  {t : End k U} {p : U →ₗ[k] V} {Q : End k U} {P : End k V}
  (H : Presentation a b t p X D) (L : Lift a t p X Q P) (C : Clears D P)

include H in
theorem Presentation.relations_map : (relations a X).map p = relations b D := by
  rw [relations,Submodule.map_sup,H.reduced_range,map_delta H.reduce,
    LinearMap.range_eq_top.mpr H.onto]
  rfl

include H L C in
theorem kill_image {v : V} (hv : v ∈ (Rees.saturation t (relations a X)).map p) :
    ∃ n : ℕ, (P ^ n) v ∈ relations b D := by
  obtain ⟨u,hu,rfl⟩ := hv
  obtain ⟨n,hn⟩ := saturated_relation H L C hu
  exact ⟨n,by rw [← (L.pow n).reduce,← H.relations_map]; exact ⟨_,hn,rfl⟩⟩

section
variable {Y Z : Type} [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {f : U →ₗ[k] Y} {s : End k Y} {q : Y →ₗ[k] Z} {g : V →ₗ[k] Z}

include H in
/-- The kernel before taking the cokernel of the symbol relations. This
applies to any realization of the two reductions. -/
theorem symbol_kernel (hf : Function.Surjective f)
    (ht : ∀ u, f (t u) = s (f u)) (hq : q.ker = s.range)
    (hg : ∀ u, g (p u) = q (f u)) :
    g.ker = f.ker.map p := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    obtain ⟨u,rfl⟩ := H.onto v
    rw [hg,← LinearMap.mem_ker,hq] at hz
    obtain ⟨w,hw⟩ := hz
    obtain ⟨z,rfl⟩ := hf w
    exact ⟨u - t z,by apply LinearMap.mem_ker.mpr; rw [map_sub,ht,hw,sub_self],
      by rw [map_sub,H.zero_shift,sub_zero]⟩
  rintro ⟨u,hu,rfl⟩
  rw [hg,LinearMap.mem_ker.mp hu,map_zero]

/-- In the quotient by the symbol relations, the remaining kernel is
exactly the image of the saturated relations. -/
theorem residual_kernel {c : (V ⧸ relations b D) →ₗ[k] Z}
    (hc : ∀ v, c ((relations b D).mkQ v) = g v)
    (hk : g.ker = (Rees.saturation t (relations a X)).map p) :
    c.ker = ((Rees.saturation t (relations a X)).map p).map (relations b D).mkQ := by
  rw [← hk]
  ext w
  constructor
  · obtain ⟨v,rfl⟩ := (relations b D).mkQ_surjective w
    rw [LinearMap.mem_ker,hc]
    exact fun h ↦ ⟨v,LinearMap.mem_ker.mpr h,rfl⟩
  rintro ⟨v,hv,rfl⟩
  rw [LinearMap.mem_ker,hc]
  exact hv

end

section
open Filtered
variable {Y Z : Type} [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k Y} {J : Levels k Z} (d : Arrow F J)
  {a' : G → End k J.rees} {b' : G → End k J.Gr}
  {X' : I → End k J.rees} {D' : I → End k J.Gr}
  (H' : Presentation a' b' J.shift J.symbol X' D')
  (hd : d.lift.range = relations a' X')

include H' hd

theorem image_kernel : d.projection.gr.ker = (Rees.saturation J.shift
    (relations a' X')).map J.symbol := by
  rw [← hd,← d.image_kernel]
  exact symbol_kernel H' d.projection_onto d.projection.lift_shift
    (Submodule.ker_mkQ _) d.projection.gr_symbol

theorem image_symbol {Q' : End k J.rees} {P' : End k J.Gr}
    (L' : Lift a' J.shift J.symbol X' Q' P') (C' : Clears D' P')
    {v : J.Gr} (hv : d.projection.gr v = 0) :
    ∃ n : ℕ, (P' ^ n) v ∈ relations b' D' := by
  rw [← LinearMap.mem_ker,image_kernel d H' hd] at hv
  exact kill_image H' L' C' hv

end

end BMSZ.AC.Relative
