import CombUnipotent.AC.RelativeLift

/-! # Correcting first cycles on representatives before division -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

variable {a : G → End k U} {b : G → End k V} {X : I → End k U} {D : I → End k V}
  {t : End k U} {p : U →ₗ[k] V} {Q : End k U} {P : End k V}
  (H : Presentation a b t p X D) (L : Lift a t p X Q P) (C : Clears D P)

include H

theorem Presentation.reduced_range :
    (first X).range.map p = (first D).range := by
  ext v
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨_,(tuple_first H.symbol w).symm⟩
  rintro ⟨w,rfl⟩
  obtain ⟨z,rfl⟩ := tuple_onto H.onto w
  exact ⟨_,⟨z,rfl⟩,tuple_first H.symbol z⟩

theorem Presentation.reduced_cov : Stable b (first D).range := by
  rw [← H.reduced_range]
  rintro g _ ⟨u,hu,rfl⟩
  exact ⟨_,H.cov g u hu,H.reduce g u⟩

/-- Lift a pair before reducing it. Its boundary upstairs is a commutator. -/
theorem Presentation.pairs : (second D).range ≤ correction a p X := by
  rintro _ ⟨w,rfl⟩
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | single ij v =>
    obtain ⟨i,j⟩ := ij
    obtain ⟨u,rfl⟩ := H.onto v
    refine ⟨second X (Finsupp.single (i,j) u),?_,?_⟩
    · change first X (second X (Finsupp.single (i,j) u)) ∈ delta a
      rw [second_single,map_sub,first_single,first_single]
      exact H.bracket i j u
    rw [second_single,map_sub,tuple_single,tuple_single,H.symbol,H.symbol,second_single]

/-- A compact error in the image of the first differential can be
removed by a tuple whose boundary was already compact upstairs. -/
theorem Presentation.compact_correction {w : I →₀ V} (hw : first D w ∈ delta b) :
    ∃ z ∈ correction a p X, first D z = first D w := by
  have sub : inside b (first D).range ≤ (correction a p X).map (first D) := by
    apply inside_le b
    rw [← H.reduced_range]
    rintro g _ ⟨u,hu,rfl⟩
    obtain ⟨z,hz⟩ := LinearMap.mem_range.mp ((first X).range.sub_mem (H.cov g u hu) hu)
    refine ⟨_,⟨z,?_,rfl⟩,?_⟩
    · change first X z ∈ delta a
      rw [hz]
      exact difference a g u
    rw [← tuple_first H.symbol,hz,map_sub,H.reduce]
  exact sub (H.below _ H.reduced_cov _ ⟨w,rfl⟩ hw)

omit H in
theorem Lift.pow (n : ℕ) (L : Lift a t p X Q P) : Lift a t p X (Q ^ n) (P ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl⟩
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact ⟨fun g u ↦ by rw [mul_apply_eq_comp,ih.compact,L.compact,mul_apply_eq_comp],
      fun u ↦ by rw [mul_apply_eq_comp,ih.shift,L.shift,mul_apply_eq_comp],
      fun u ↦ by rw [mul_apply_eq_comp,L.reduce,ih.reduce,mul_apply_eq_comp],
      fun i u ↦ by rw [mul_apply_eq_comp,ih.move,L.move,mul_apply_eq_comp]⟩

omit H in
theorem Lift.correct (L : Lift a t p X Q P) {w : I →₀ V} (hw : w ∈ correction a p X) :
    tuple I P w ∈ correction a p X := by
  obtain ⟨u,hu,rfl⟩ := hw
  refine ⟨tuple I Q u,?_,?_⟩
  · change first X (tuple I Q u) ∈ delta a
    rw [← tuple_first L.move]
    exact maps_delta L.compact (Submodule.mem_comap.mp hu)
  ext i
  exact L.reduce (u i)

include L C in
theorem Presentation.clear_compact {w : I →₀ V} (hw : first D w ∈ delta b) :
    ∃ n : ℕ, tuple I (P ^ n) w ∈ correction a p X := by
  obtain ⟨z,hz,he⟩ := H.compact_correction hw
  obtain ⟨n,hn⟩ := C (w-z) (by rw [map_sub,he,sub_self])
  rw [map_sub] at hn
  exact ⟨n,(correction a p X).sub_mem_iff_left ((L.pow n).correct hz) |>.mp (H.pairs hn)⟩

end BMSZ.AC.Relative
