import CombUnipotent.Analysis.PositiveWave
import CombUnipotent.Analysis.SymplecticRestriction

/-! # Restriction to the common source in the two oscillator pieces -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory TensorIdentification RootDensity

variable {G H X Y : Type*} [Group G] [Group H] [Group X] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X] [TopologicalSpace Y]
  {b c l : ℕ}

namespace Oscillator

/-- Only the action of the source group is needed in the split model. -/
structure Restriction (O : Oscillator (H × G) l) (B : Oscillator G b) (C : Oscillator G c) where
  e : Product b c ≃L[ℂ] Model l
  norm : ∀ z y, ‖wave (e (pureTensor z y))‖ = ‖wave z‖ * ‖wave y‖
  act : ∀ g z y, (O.atPoint (1,g)).op (e (pureTensor z y)) =
    e (pureTensor ((B.atPoint g).op z) ((C.atPoint g).op y))

variable {O : Oscillator (H × G) l} {B : Oscillator G b} {C : Oscillator G c}
  {e : Product b c ≃L[ℂ] Model l}

def Restriction.ofSplits {A : Oscillator (G × X) b} {D : Oscillator (Y × G) c}
    {j : X →* H} {ι : Y →* H} (h : Splits e O A D j ι) :
    Restriction O (Symplectic.swap A).second D.second where
  e := e
  norm := h.norm
  act g z y := by simpa only [map_one,mul_one] using! h.act 1 1 g z y

def Restriction.ofJoined (p : Fin b ⊕ Fin c ≃ Fin l)
    (h : ∀ g z y u, (O.atPoint (1,g)).op (e (pureTensor z y)) (join p u) =
      (B.atPoint g).op z u.1 * (C.atPoint g).op y u.2) : Restriction O B C := by
  have h₀ (z y u) : e (pureTensor z y) (join p u) = z u.1 * y u.2 := by
    have he := h 1 z y u
    change (O.atPoint 1).op (e (pureTensor z y)) (join p u) =
      (B.atPoint 1).op z u.1 * (C.atPoint 1).op y u.2 at he
    rwa [O.one,B.one,C.one] at he
  refine ⟨e,fun z y ↦ product_norm p z y _ (h₀ z y),?_⟩
  intro g z y
  apply SchwartzMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (join p).surjective v
  rw [h,h₀]

theorem Restriction.coeff (R : Restriction O B C) (g : G) (z z' : Model b) (y y' : Model c) :
    O.coeff (1,g) (R.e (pureTensor z' y')) (conjugation (R.e (pureTensor z y))) =
    B.coeff g z' (bar z) * Positive.coeff C.hilbert.act (wave y) (wave y') g := by
  rw [C.wave_coeff]
  change O.coeff (1,g) _ (bar _) = _
  simp only [Oscillator.coeff,Implementer.coeff_apply,bar_bar,R.act]
  exact product_pairing R.e R.norm _ _ _ _

variable {K : Type*} [TopologicalSpace K] {a s : Signature}
  {t : G → Coord a.rank} {r : H → Coord s.rank}

def sourceChart (h : a.kind = s.kind.dual)
    (D : CartanFrames K O s.copies s.zeroWeights a.zeroWeights
      (r ∘ Prod.fst) (t ∘ Prod.snd)) (he : r 1 = 0) :
    OscillatorChart K l O.second.coeff s.kind.mult a.dim s.dim t (fun _ ↦ (0 : Coord 0)) := by
  have d := Symplectic.lastChart h D he
  rw [h,Kind.dual_mult] at d
  exact d

def jointChart (h : a.kind = s.kind.dual)
    (D : CartanFrames K O s.copies s.zeroWeights a.zeroWeights
      (r ∘ Prod.fst) (t ∘ Prod.snd)) :
    OscillatorChart K l O.coeff a.kind.mult s.dim a.dim (r ∘ Prod.fst) (t ∘ Prod.snd) := by
  rw [h,Kind.dual_mult]
  exact Symplectic.firstChart h D

end Oscillator
end BMSZ.Analysis.Heisenberg
