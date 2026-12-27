import CombUnipotent.Analysis.IntegralMarkTraceAdmissible

/-! # The grading signature from an arbitrary list of primitive dimensions -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}

variable {x : Module.End ℂ V}

theorem dim_layer (he : x ∈ C.p) (n : ℕ) (ha : a*a = 1) :
    finrank ℂ (layer C x n a) = finrank ℂ (C.kernelEnd x n a) +
      finrank ℂ (layer C x (n+1) (-a)) := by
  have hd := Parabolic.dim_image (layer C x n a) x
  have hu : (layer C x n a).map x = layer C x (n+1) (-a) := by
    ext y
    exact ⟨by rintro ⟨v,hv,rfl⟩; exact layer_step he n a _ hv,layer_preimage he n ha⟩
  rw [← hd,hu,add_comm]
  rw [layer,kernelEnd,inf_assoc,layer]

theorem row_head (E : ILS) (n : ℕ) :
    SYD.hd (E.unmark.drop n) =
      ((cell E n 1).natAbs,(cell E n (-1)).natAbs) := by
  rw [← value_width,SYD.hd,value,value]
  simp only [List.getD,List.getElem?_drop,Nat.add_zero]

theorem dimension_step (he : x ∈ C.p) (hn : IsNilpotent x) (hE : Fits C x E) (n : ℕ) :
    let S := E.unmark.drop n
    let p := finrank ℂ (layer C x n 1)
    let q := finrank ℂ (layer C x n (-1))
    p = (sig S).1 ∧ q = (sig S).2 ∧
    finrank ℂ (C.kernelEnd x n 1) + q = p + (fc S).2 ∧
    finrank ℂ (C.kernelEnd x n (-1)) + p = q + (fc S).1 := by
  obtain ⟨d,hd⟩ := hn
  suffices h : ∀ r n, d + E.unmark.length ≤ n + r →
      finrank ℂ (layer C x n 1) = (sig (E.unmark.drop n)).1 ∧
      finrank ℂ (layer C x n (-1)) = (sig (E.unmark.drop n)).2 ∧
      finrank ℂ (C.kernelEnd x n 1) + finrank ℂ (layer C x n (-1)) =
        finrank ℂ (layer C x n 1) + (fc (E.unmark.drop n)).2 ∧
      finrank ℂ (C.kernelEnd x n (-1)) + finrank ℂ (layer C x n 1) =
        finrank ℂ (layer C x n (-1)) + (fc (E.unmark.drop n)).1 from
    h _ n (Nat.le_add_left _ n)
  intro r
  induction r with
  | zero =>
    intro j hj
    have hz : x^j = 0 := pow_eq_zero_of_le (by omega) hd
    have hl (b : ℂ) : layer C x j b = ⊥ := by rw [layer,hz,range_zero,inf_bot_eq]
    have he (b : ℂ) : C.kernelEnd x j b = ⊥ := by rw [kernelEnd,hz,range_zero,inf_bot_eq]
    rw [hl,hl,he,he]
    simp [List.drop_eq_nil_of_le (by omega : E.unmark.length ≤ j),sig,fc]
  | succ r ih =>
    intro j hj
    obtain ⟨hp,hq,hk,hl⟩ := ih (j+1) (by omega)
    have hf (L : SYD) : fc L =
        ((SYD.hd L).1+(fc L.tail).2,(SYD.hd L).2+(fc L.tail).1) := by cases L <;> rfl
    rw [sig_split (E.unmark.drop j),hf (E.unmark.drop j),row_head,List.tail_drop,
      hE j 1 (.inl rfl),hE j (-1) (.inr rfl)]
    have hi := dim_layer he j (show (1:ℂ)*1 = 1 by simp)
    have hj' := dim_layer he j (show (-1:ℂ)*(-1) = 1 by simp)
    rw [neg_neg] at hj'
    have hu := C.kernelEndPiece_add_finrank x j 1
    have hv := C.kernelEndPiece_add_finrank x j (-1)
    dsimp only
    omega

theorem signature_eq (he : x ∈ C.p) (hn : IsNilpotent x) (hE : Fits C x E) :
    C.gradingSignature = sig E.unmark := by
  obtain ⟨hp,hq,_⟩ := dimension_step he hn hE 0
  have h : range (1 : Module.End ℂ V) = ⊤ := range_eq_top.mpr (fun x ↦ ⟨x,rfl⟩)
  rw [layer,pow_zero,h,inf_top_eq,List.drop_zero] at hp hq
  exact Prod.ext hp hq

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
