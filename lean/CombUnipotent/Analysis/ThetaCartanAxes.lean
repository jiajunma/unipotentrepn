import CombUnipotent.Analysis.ThetaRealBasis

/-! # The trace tensor and its Cartan decomposition -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie

open ClassicalSpace RootDensity LinearMap Finset
open scoped Classical ComplexConjugate

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {R : Signature}

def tracePair (R : Signature) (X Y : real C) : ℝ :=
  -(trace ℂ V (X.val * Y.val)).re / mass R

theorem tracePair_symm (X Y : real C) : tracePair R X Y = tracePair R Y X := by
  rw [tracePair,tracePair,trace_mul_comm]

theorem tracePair_neg (X Y : real C) : tracePair R (-X) Y = -tracePair R X Y := by
  simp [tracePair,neg_div]

abbrev CompactIndex (C : ClassicalSpace V) := Fin (Module.finrank ℝ (compactReal C))
abbrev SplitIndex (C : ClassicalSpace V) := Fin (Module.finrank ℝ (noncompact C))

structure CartanAxes (C : ClassicalSpace V) (R : Signature) where
  a : CompactIndex C → real C
  p : SplitIndex C → real C
  fixed : ∀ i, C.theta (a i).val = (a i).val
  flipped : ∀ j, C.theta (p j).val = -(p j).val
  ortho : ∀ i j, hs C R (a i).val (a j).val = if i = j then 1 else 0
  compact : ∀ X ∈ compactReal C, ∑ i, hs C R (a i).val X • (a i).val = X
  split : ∀ X ∈ noncompact C, ∑ j, hs C R (p j).val X • (p j).val = X

namespace CartanAxes

theorem exists_axes [FiniteDimensional ℂ V] (C : ClassicalSpace V) (R : Signature) :
    Nonempty (CartanAxes C R) := by
  obtain ⟨a,ha,hax,he⟩ := real_axes R (compactReal C) (C := C) fun _ hx ↦ hx.1
  obtain ⟨p,hp,_,he'⟩ := real_axes R (noncompact C) (C := C) fun _ hx ↦ hx.1
  exact ⟨⟨a,p,fun i ↦ (ha i).2,fun i ↦ (hp i).2,hax,he,he'⟩⟩

variable (d : CartanAxes C R)

theorem compact_trace [FiniteDimensional ℂ V] (i j : CompactIndex C) :
    trace ℂ V ((d.a i).val * (d.a j).val) = if i = j then -(mass R : ℂ) else 0 := by
  rw [trace_compact_pair (C := C) (R := R) ⟨(d.a i).prop,d.fixed i⟩
    ⟨(d.a j).prop,d.fixed j⟩,d.ortho]
  split <;> simp

theorem expansion (X : real C) (hx : C.theta X.val = X.val) :
    ∑ i, tracePair R (d.a i) X • d.a i = X := by
  apply Subtype.ext
  change (real C).subtype _ = X.val
  rw [map_sum]
  simp only [map_smul,Submodule.subtype_apply]
  have h := d.compact X.val ⟨X.prop,hx⟩
  simpa only [hs_apply,d.fixed,tracePair] using h

theorem decomposition (X : real C) :
    (∑ i, tracePair R (d.a i) X • d.a i) - (∑ j, tracePair R (d.p j) X • d.p j) = X := by
  obtain ⟨⟨Y,Z⟩,⟨hy,hy',hz,hz',he⟩,_⟩ := C.real_decomposition X.prop.1 X.prop.2
  change Y + Z = X.val at he
  obtain ⟨hyg,ht⟩ := C.mem_k.mp hy
  obtain ⟨hzg,hu⟩ := C.mem_p.mp hz
  have hk (i) : tracePair R (d.a i) X = hs C R (d.a i).val Y := by
    rw [tracePair,← he,← d.fixed i,← hs_apply,map_add,hs_parity (d.fixed i) hu,add_zero,d.fixed]
  have hp (j) : tracePair R (d.p j) X = -hs C R (d.p j).val Z := by
    have hh := hs_parity (R := R) ht (d.flipped j)
    rw [hs_symm] at hh
    have hl : tracePair R (d.p j) X = -hs C R (d.p j).val X.val := by
      simp [tracePair,hs_apply,d.flipped,neg_div]
    rw [hl,← he,map_add,hh,zero_add]
  apply (real C).subtype_injective
  simp only [map_sub,map_sum,map_smul,Submodule.subtype_apply,hk,hp,neg_smul,sum_neg_distrib,
    sub_neg_eq_add]
  rw [d.compact Y ⟨⟨hyg,hy'⟩,ht⟩,d.split Z ⟨⟨hzg,hz'⟩,hu⟩,he]

def axis : CompactIndex C ⊕ SplitIndex C → real C := Sum.elim d.a d.p

def dualAxis : CompactIndex C ⊕ SplitIndex C → real C := Sum.elim d.a (fun j ↦ -d.p j)

theorem forward (X : real C) :
    ∑ i, tracePair R (d.dualAxis i) X • d.axis i = X := by
  refine Eq.trans ?_ (d.decomposition X)
  rw [Fintype.sum_sum_type,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  change tracePair R (-d.p j) X • d.p j = -(tracePair R (d.p j) X • d.p j)
  rw [tracePair_neg]
  exact _root_.neg_smul (tracePair R (d.p j) X) (d.p j)

theorem backward (X : real C) :
    ∑ i, tracePair R (d.axis i) X • d.dualAxis i = X := by
  simpa only [Fintype.sum_sum_type,dualAxis,axis,Sum.elim_inl,Sum.elim_inr,
    smul_neg,sum_neg_distrib,sub_eq_add_neg] using d.decomposition X

end CartanAxes
end BMSZ.Analysis.Polar.Lie
