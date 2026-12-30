import CombUnipotent.Howe.ScalarSymArrow
import CombUnipotent.Theory.SiegelSymSpectrumAttach

/-! # A barrier bound without a parity restriction on the common grade -/

noncomputable section
namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.Family GoodIntegral.OscillatorChoice.Rallis
open SiegelBarrier (Stable Coefficient Weight rate)
open SiegelSymCasimir
open Fischer.Skew.Compact (Adjacent)
open scoped Classical
set_option maxHeartbeats 1600000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

/-- Twice the shift in the direct and the conjugate picture. -/
def signedShift (n α : ℕ) (b : Bool) : ℤ :=
  if b then 2*((n:ℤ)+1) - ((n:ℤ)+1+α) else (n:ℤ)+1+α

namespace Picture
variable (D : Picture B n)

/-- Actual first derivatives with the doubled parameter before taking its floor. -/
def ShiftBoosts (α : ℕ) : Prop :=
  ∀ b a (i : Fin n) p, SiegelSymmetric.Symmetric p →
    D.embed b a (shiftDirection (signedShift n α b) a i p) ∈
      SiegelBarrier.first L (ℂ ∙ D.embed b a p)

variable {D} (T : Types D) {x y : Fin n → ℤ} {i : Fin n}
  {α : ℕ} (rows : D.Rows) (boosts : D.ShiftBoosts α)

include T rows boosts in
/-- Project the derivative of a single line onto the neighboring type. -/
theorem shift_enter (b : Bool) (h : Adjacent x y i)
    (he : 4*x i + signedShift n α b - 2*i.val ≠ 0) (c : ℤ) :
    Coefficient L (T.label (sign b x)) (T.label (sign b y)) c := by
  obtain ⟨a,p,q,hp,hq,hd⟩ := shift_arrow h he
  have hv := (T.vector b x h.low a p hp).1
  have hw := T.vector b y h.high a q hq
  let V := SiegelBarrier.first L (T.label (sign b x))
  have hv' : ℂ ∙ D.embed b a p ≤ T.label (sign b x) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have hs : Stable L V := SmallD.stable_first (T.simple _ (ordered b h.low)).stable
  refine ⟨_,hw.1,hw.2,V.smul_mem _ ?_⟩
  exact hd (V.comap (D.embed b a)) (rows _ _ _ hs)
    (Tube.Picture.monotone hv' (boosts b a i p hp.sym))

include T rows boosts in
/-- A zero comparison rate needs no derivative. Every open comparison wall
has nonzero actual coefficient in both orientations. -/
theorem shift_both {d : ℕ} (hd : d = (n+1+α)/2) (hx : Weight d x) (hy : Weight d y)
    (h : y i = x i + 2) (hs : ∀ j, j ≠ i → y j = x j) :
    Coefficient L (T.label (half d x)) (T.label (half d y)) (rate i x y) ∧
    Coefficient L (T.label (half d y)) (T.label (half d x)) (rate i y x) := by
  have hx' := SiegelSymSpectrum.ordered hx
  have hy' := SiegelSymSpectrum.ordered hy
  by_cases he : x i = i.val
  · have h₁ : rate i x y = 0 := by unfold rate; split <;> omega
    have h₂ : rate i y x = 0 := by unfold rate; split <;> omega
    rw [h₁,h₂]
    exact ⟨zero (T.simple _ hy'),zero (T.simple _ hx')⟩
  have hn : 2*half d x i + (↑((n+1+α)/2 : ℕ) : ℤ) - i.val ≠ 0 := by
    rw [← hd,← full,full_half hx]
    exact sub_ne_zero.mpr he
  have ha := adjacent hx hy h hs
  have hu := shift_open (α := α) i hn
  refine ⟨shift_enter T rows boosts false ha hu _,?_⟩
  have hm : 4*mirror (half d y) i.rev + signedShift n α true - 2*i.rev.val ≠ 0 := by
    rw [signedShift,if_pos rfl,shift_reverse ha]
    exact neg_ne_zero.mpr hu
  have hr := shift_enter T rows boosts true (reversed ha) hm (rate i y x)
  simpa only [sign,ite_true,twice] using hr

/-- The floor of the actual shift suffices for the bound. No equality of lengths is asserted. -/
def shiftSpectrum {d : ℕ} (hd : d = (n+1+α)/2) (rows : D.Rows) (boosts : D.ShiftBoosts α) :
    SiegelBarrier.Spectrum L n d where
  label x V := T.label (half d x) = V
  classify := by
    intro V hv
    obtain ⟨x,hx,rfl⟩ := T.classify V hv
    exact ⟨full d x,full_weight hx d,by rw [half_full]⟩
  character := by
    intro r
    let t : ℤ := ((SiegelBarrier.value d r.val : ℤ)-d)/2
    refine ⟨D.character t,?_⟩
    rintro V rfl
    change ∀ v ∈ T.label (scalar n t), _
    rw [line T]
    exact D.acts t
  transition := by
    rintro x y hx hy i h hs V _ rfl
    refine ⟨T.label (half d y),T.simple _ (SiegelSymSpectrum.ordered hy),rfl,?_⟩
    rcases h with h|h
    · exact shift_both T rows boosts hd hx hy h hs
    exact (shift_both T rows boosts hd hy hx h (fun j hj ↦ (hs j hj).symm)).symm

end Picture
end BMSZ.Theory.SiegelSymSpectrum
