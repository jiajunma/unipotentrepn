import CombUnipotent.Theory.WavefrontKirillovOrbit

/-! # The Kirillov form for the real trace pairing -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def kirillov (C : ClassicalSpace V) (X : Module.End ℂ V) :
    LinearMap.BilinForm ℝ (orbitTangent C X) :=
  (llcomp ℝ (orbitTangent C X) (Chart V) ℝ).flip (orbitTangent C X).subtype |>.comp
    (tracePhase.comp ((realLie C).subtype.comp (orbitLift C X)))

theorem kirillov_apply (u v : orbitTangent C X) {a : Chart V}
    (ha : orbitDifferential X a = u.val) :
    kirillov C X u v = tracePhase a v.val := by
  obtain ⟨b,_,hb⟩ := v.prop
  change tracePhase (orbitLift C X u).val v.val = _
  have h := orbit_trace X (orbitLift C X u).val b
  have h' := orbit_trace X a b
  rw [orbitLift_right,hb] at h
  rw [ha,hb] at h'
  exact add_left_cancel (h.trans h'.symm)

theorem kirillov_vector (a : realLie C) (v : orbitTangent C X) :
    kirillov C X (orbitVector C X a) v = tracePhase a.val v.val :=
  kirillov_apply _ _ rfl

theorem kirillov_skew (u v : orbitTangent C X) :
    kirillov C X u v + kirillov C X v u = 0 := by
  obtain ⟨a,rfl⟩ := orbitVector_onto C X u
  obtain ⟨b,rfl⟩ := orbitVector_onto C X v
  rw [kirillov_vector,kirillov_vector,add_comm]
  change pairing b.val (orbitDifferential X a.val) + pairing a.val (orbitDifferential X b.val) = _
  rw [pairing_symmetric b.val]
  exact orbit_trace X a.val b.val

theorem kirillov_alternating (C : ClassicalSpace V) (X : Module.End ℂ V) :
    (kirillov C X).IsAlt := by
  intro u
  linarith only [kirillov_skew u u]

theorem kirillov_nondegenerate (hx : RealElement C X) :
    (kirillov C X).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr
  refine eq_bot_iff.mpr ?_
  intro u hu
  apply Subtype.ext
  by_contra hn
  let a : realLie C := ⟨_,cartan_real (tangent_real hx u.prop)⟩
  have h := kirillov_skew u (orbitVector C X a)
  rw [LinearMap.mem_ker.mp hu,LinearMap.zero_apply,zero_add,kirillov_vector] at h
  exact (cartan_negative (tangent_real hx u.prop) hn).ne h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
