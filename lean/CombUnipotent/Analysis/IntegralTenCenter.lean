import CombUnipotent.Analysis.IntegralTenHarishChandra
import CombUnipotent.Analysis.IntegralTenBalance

/-! # Evaluation of the invariant center in Przebinda's transfer -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity
variable {Z R : Type*} (s : Signature)

/-- The Harish-Chandra image for the full classical group is symmetric
in the squared coordinates, including the disconnected orthogonal case. -/
structure Center (s : Signature) (Z R : Type*) where
  incl : Z → R
  value : Z → Multiset ℂ → ℂ
  separates : ∀ z z', (∀ l : List ℂ, l.length = s.dim/2 →
    value z (l.map (· ^ 2)) = value z' (l.map (· ^ 2))) → incl z = incl z'

namespace Center
variable {s a : Signature}

def point (l : List ℤ) : List ℂ := l.map fun j : ℤ ↦ (j : ℂ) / 2

def eval (C : Center s Z R) (l : List ℂ) (z : Z) : ℂ := C.value z (l.map (· ^ 2))

def character (C : Center s Z R) (xs : DualPart) : Z → ℂ := C.eval (point (Neutral.values xs))

theorem perm (C : Center s Z R) {l r : List ℤ} (h : l.Perm r) (z : Z) :
    C.eval (point l) z = C.eval (point r) z :=
  congrArg (C.value z) (Multiset.coe_eq_coe.mpr ((h.map (fun j : ℤ ↦ (j : ℂ) / 2)).map (· ^ 2)))

theorem neg (C : Center s Z R) (l : List ℂ) (z : Z) :
    C.eval (l.map Neg.neg) z = C.eval l z := by
  simp [eval,Function.comp_def]

variable [Ring R] [Algebra ℂ R] {G : Type*} {D : Directions G R}

/-- Principal antiautomorphism in Harish-Chandra coordinates. -/
def Transpose (C : Center s Z R) (S : Antipode D) : Prop :=
  ∀ z, ∃ z', S.op (C.incl z) = C.incl z' ∧
    ∀ l : List ℂ, l.length = s.dim/2 → C.eval l z' = C.eval (l.map Neg.neg) z

theorem Transpose.fixed {C : Center s Z R} {S : Antipode D}
    (h : C.Transpose S) (z : Z) : S.op (C.incl z) = C.incl z := by
  obtain ⟨z',he,hl⟩ := h z
  exact he.trans (C.separates z' z (fun l h ↦ (hl l h).trans (C.neg _ _)))

end Center

variable {Z' R' W : Type*} [AddCommGroup W] [Module ℂ W]
  [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R']
  {s a : Signature} {C : Center s Z R} {C' : Center a Z' R'}
  {w : R →ₐ[ℂ] Module.End ℂ W} {w' : R' →ₐ[ℂ] Module.End ℂ W}

/-- The oscillator identity (1.11) and the formula of Theorem 1.19,
specified before choosing an orbit or a source representation. -/
structure Przebinda (C : Center s Z R) (C' : Center a Z' R')
    (w : R →ₐ[ℂ] Module.End ℂ W) (w' : R' →ₐ[ℂ] Module.End ℂ W) where
  transfer : Z → Z'
  image : a.dim/2 ≤ s.dim/2 → ∀ z, w (C.incl z) = w' (C'.incl (transfer z))
  spectral : a.dim/2 ≤ s.dim/2 → ∀ (l : List ℂ), l.length = a.dim/2 →
    ∀ z, C'.eval l (transfer z) = C.eval (l ++ Center.point (Neutral.tail s a)) z

theorem Przebinda.character (T : Przebinda C C' w w') {x : ℕ} {xs : DualPart}
    (h : Neutral.Delete s a x xs) (z : Z) :
    C'.character xs (T.transfer z) = C.character (x :: xs) z := by
  unfold Center.character
  rw [T.spectral h.rank _ (by simp [Center.point,Neutral.rank_eq h.once])]
  have hp := C.perm h.parameter_perm z
  simpa only [Center.point,List.map_append] using hp

end InductionStep

end BMSZ.Analysis.SectionTen
