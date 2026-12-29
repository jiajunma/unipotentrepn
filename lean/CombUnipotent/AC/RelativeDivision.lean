import CombUnipotent.AC.RelativeCorrection
import CombUnipotent.AC.ReesMembership

/-! # Division of a relation after clearing one target operator -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

variable {a : G → End k U} {b : G → End k V} {X : I → End k U} {D : I → End k V}
  {t : End k U} {p : U →ₗ[k] V} {Q : End k U} {P : End k V}
  (H : Presentation a b t p X D) (L : Lift a t p X Q P) (C : Clears D P)

theorem mem_relations {v : U} :
    v ∈ relations a X ↔ ∃ w, v - first X w ∈ delta a := by
  constructor
  · intro hv
    obtain ⟨_,⟨w,rfl⟩,u,hu,rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨w,by rwa [add_sub_cancel_left]⟩
  rintro ⟨w,hw⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨w,rfl⟩,_,hw,add_sub_cancel _ _⟩

include H

theorem Presentation.zero_shift (u : U) : p (t u) = 0 := by
  rw [← LinearMap.mem_ker,H.exact]
  exact ⟨u,rfl⟩

theorem Presentation.shift_relation (v : U) (hv : v ∈ relations a X) :
    t v ∈ relations a X := by
  obtain ⟨w,hw⟩ := mem_relations.mp hv
  refine mem_relations.mpr ⟨tuple I t w,?_⟩
  rw [← tuple_first H.move,← map_sub]
  exact maps_delta H.shift hw

theorem Presentation.shift_delta {u : U} (hu : t u ∈ delta a) : u ∈ delta a := by
  rw [← H.above.preimage H.shift H.inj]
  exact hu

theorem Presentation.reduce_compact {v : U} {w : I →₀ U}
    (hw : t v - first X w ∈ delta a) : first D (tuple I p w) ∈ delta b := by
  have he := maps_delta H.reduce hw
  rw [map_sub,H.zero_shift,zero_sub,tuple_first H.symbol] at he
  exact (delta b).neg_mem_iff.mp he

omit H in
theorem Lift.tuple_reduce (L : Lift a t p X Q P) (w : I →₀ U) :
    tuple I p (tuple I Q w) = tuple I P (tuple I p w) := by
  ext i
  exact L.reduce (w i)

include L in
theorem divide_corrected {v : U} {w : I →₀ U}
    (hw : t v - first X w ∈ delta a)
    (hc : tuple I P (tuple I p w) ∈ correction a p X) :
    Q v ∈ relations a X := by
  obtain ⟨u,hu,he⟩ := hc
  have hz : tuple I p (tuple I Q w - u) = 0 := by
    rw [map_sub,L.tuple_reduce,he,sub_self]
  obtain ⟨z,hz⟩ := tuple_divide H.inj H.exact _ hz
  refine mem_relations.mpr ⟨z,H.shift_delta ?_⟩
  rw [map_sub,← L.shift,tuple_first H.move,hz,map_sub,← tuple_first L.move,
    sub_sub_eq_add_sub,add_sub_right_comm,← map_sub]
  exact (delta a).add_mem (maps_delta L.compact hw) (Submodule.mem_comap.mp hu)

include L C

/-- Divide by one copy of the shift, on the actual representatives. -/
theorem lower_relation {v : U} (hv : t v ∈ relations a X) :
    ∃ n : ℕ, (Q ^ n) v ∈ relations a X := by
  obtain ⟨w,hw⟩ := mem_relations.mp hv
  obtain ⟨n,hn⟩ := H.clear_compact L C (H.reduce_compact hw)
  exact ⟨n,divide_corrected H (L.pow n) hw hn⟩

theorem lower_order {v : U} (r : ℕ) (hv : (t ^ r) v ∈ relations a X) :
    ∃ n : ℕ, (Q ^ n) v ∈ relations a X := by
  induction r generalizing v with
  | zero => exact ⟨0,by simpa using hv⟩
  | succ r ih =>
    rw [pow_succ,mul_apply_eq_comp] at hv
    obtain ⟨n,hn⟩ := ih hv
    rw [(L.pow n).shift] at hn
    obtain ⟨m,hm⟩ := lower_relation H L C hn
    exact ⟨m+n,by rwa [pow_add,mul_apply_eq_comp]⟩

theorem saturated_relation {v : U} (hv : v ∈ Rees.saturation t (relations a X)) :
    ∃ n : ℕ, (Q ^ n) v ∈ relations a X := by
  obtain ⟨r,hr⟩ := (Rees.saturation_mem _ _ H.shift_relation v).mp hv
  exact lower_order H L C r hr

end BMSZ.AC.Relative
