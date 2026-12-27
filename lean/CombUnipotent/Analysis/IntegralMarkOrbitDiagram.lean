import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # The signed diagram of the source moment from descent -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

omit [FiniteDimensional ℂ V] in
theorem fits_iff : Fits C x E ↔ ∀ n,
    value E.unmark n =
      (finrank ℂ (C.kernelEndPiece x n 1),finrank ℂ (C.kernelEndPiece x n (-1))) := by
  simp only [value_width,Prod.mk.injEq]
  refine ⟨fun h n ↦ ⟨h n 1 (.inl rfl),h n (-1) (.inr rfl)⟩,?_⟩
  rintro h n a (rfl|rfl)
  · exact (h n).1
  · exact (h n).2

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem point_iff (hE : Fits C x E) (hF : Fits D y F) :
    point E.unmark = point F.unmark ↔ SameRows C D x y := by
  simp only [point_eq,fits_iff.mp hE,fits_iff.mp hF,Prod.mk.injEq]
  refine ⟨?_,fun h n ↦ ⟨h n 1 (.inl rfl),h n (-1) (.inr rfl)⟩⟩
  rintro h n a (rfl|rfl)
  · exact (h n).1
  · exact (h n).2

theorem orbit_iff {z : Module.End ℂ V} (hx : x ∈ C.p) (hz : z ∈ C.p)
    (hn : IsNilpotent x) (hn' : IsNilpotent z) (hE : Fits C x E) (hF : Fits C z F) :
    point E.unmark = point F.unmark ↔ ∃ i ∈ C.complexK, i.conj x = z :=
  (point_iff hE hF).trans (same_iff hx hz hn hn')

theorem first_dims (hx : x ∈ C.p) (hn : IsNilpotent x) (hF : Fits C x F) :
    (finrank ℂ ↥(C.S.eigenspace 1 ⊓ range x),
      finrank ℂ ↥(C.S.eigenspace (-1) ⊓ range x)) = sig F.unmark.tail := by
  obtain ⟨hp,hq,_⟩ := dimension_step hx hn hF 1
  simp only [layer,List.drop_one] at hp hq
  exact Prod.ext hp hq

theorem from_cut {s : Signs} (hc : CutTail s E.unmark F.unmark) (n : ℕ) :
    value E.unmark n = value F.unmark (n+1) + (if n = 0 then s else 0) := by
  have h := point_eq.mp hc.2 n
  rw [value_succ,h]
  cases n with
  | zero =>
    rw [value_head,remove,value_head,hd_cons,ite_eq_left rfl]
    exact Prod.ext (Nat.sub_add_cancel hc.1.1).symm (Nat.sub_add_cancel hc.1.2).symm
  | succ n => rw [remove,value_succ,value_succ,List.tail_cons,ite_eq_right (Nat.succ_ne_zero _),add_zero]

theorem source_fit (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hn : IsNilpotent (C.momentLeft D f))
    (hF : Fits C (C.momentLeft D f) F) (hE : D.gradingSignature = sig E.unmark)
    (hc : Descends F.unmark E.unmark) : Fits D (C.momentRight D f) E := by
  have hm := first_dims (C.momentLeft_mem_p D hd _ hf) hn hF
  have hh := (C.range_nondegenerate_iff D f).mpr hk
  refine fits_iff.mpr fun n ↦ ?_
  rw [from_cut hc.cut n,fits_iff.mp hF,← hE,← hm,
    C.descent_multiplicity D f hd hf hh,C.descent_multiplicity D f hd hf hh]
  split <;> rfl

end BMSZ.ClassicalSpace.PolarOrbit.Graded
