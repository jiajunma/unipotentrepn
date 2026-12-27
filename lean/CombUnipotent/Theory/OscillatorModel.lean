import CombUnipotent.Theory.RowCharacters
import CombUnipotent.Analysis.TensorCongr

/-! # The oscillator tensor at a fixed signature before passing to coinvariants -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis (CompletedTensor pureTensor Model)
open Analysis.Heisenberg
variable {S A : Stage} {T : Tower} {C : Charts T}
  {s : Kind} {z w : Signs} {a : T.A} {x : ℕ} {l : ℕ} {X : Smooth A}

/-- Comparison on the tower's own source representative, before a source
of the recursive construction has been chosen. It fixes the polarization
and the scalar normalization of the oscillator on this dual pair. -/
structure OscillatorModel (u : Position C S s z) (v : Position C A s.dual w)
    (Ω : Oscillator (S.G × A.G) l) (a : T.A) where
  i : CompletedTensor (T.rep s.dual w a).V (Model l) ≃L[ℂ] (T.tensor s z w a).V
  source_act : ∀ h b y,
    i (pureTensor ((T.rep s.dual w a).act (v.group h) b) (source Ω h y)) =
      (T.tensor s z w a).act (1,v.group h) (i (pureTensor b y))
  target_act : ∀ g b y, i (pureTensor b ((target Ω).act g y)) =
      (T.tensor s z w a).act (u.group g,1) (i (pureTensor b y))

namespace OscillatorModel
variable {u : Position C S s z} {v : Position C A s.dual w}
  {R : Theta S X x}

def transfer (d : OscillatorModel u v R.Ω a)
    (e : X.E ≃L[ℂ] (T.rep s.dual w a).V)
    (he : ∀ h b, e (R.input h b) = (T.rep s.dual w a).act (v.group h) (e b)) :
    TensorComparison R (T.tensor s z w a) u.group v.group where
  i := (CompletedTensor.congr e (ContinuousLinearEquiv.refl ℂ _)).trans d.i
  second h b y := by
    simp only [ContinuousLinearEquiv.trans_apply,CompletedTensor.congr_pure,
      ContinuousLinearEquiv.refl_apply,he]
    exact d.source_act _ _ _
  first g b y := by
    simp only [ContinuousLinearEquiv.trans_apply,CompletedTensor.congr_pure,
      ContinuousLinearEquiv.refl_apply]
    exact d.target_act _ _ _

/-- The pre-twist is performed on the source. The unitary character
of the smooth realization agrees with the character of the class. -/
theorem twisted_input (v : Position C A s.dual w) (d : CharacterOp T s.dual w)
    (h : C.Presents X a) (hd : ∀ g, d.χ (v.group g) = R.before.val g) :
    d.perm a ∈ T.cw s.dual w ∧
    ∃ e : X.E ≃L[ℂ] (T.rep s.dual w (d.perm a)).V,
      ∀ g b, e (R.input g b) = (T.rep s.dual w (d.perm a)).act (v.group g) (e b) := by
  obtain ⟨ha,i,hi⟩ := v.presents.mp h
  let j := d.model a ha
  refine ⟨(d.cw a).mp ha,i.trans j.e,fun g b ↦ ?_⟩
  change j.e (i (R.before.val g • X.π g b)) = _
  rw [map_smul,hi,← hd,j.comm]
  rfl

/-- The post-twist is performed on the quotient. The only theorem
about the full lift invoked here is preservation of the CW category. -/
theorem quotient (u : Position C S s z) (v : Position C A s.dual w)
    (hc : T.HoweCW) (hp : T.pair s z w)
    (ht : ∀ b ∈ T.cw s.dual w, Nonempty (OscillatorModel u v R.Ω b))
    (d : CharacterOp T s.dual w) (f : CharacterOp T s z)
    (hd : ∀ g, d.χ (v.group g) = R.before.val g)
    (hf : ∀ g, f.χ (u.group g) = R.after.val g) (h : C.Presents X a) :
    C.Presents R.rep (f.perm (T.lift s z w (d.perm a))) := by
  obtain ⟨ha,e,he⟩ := twisted_input v d h hd
  obtain ⟨b⟩ := ht _ ha
  obtain ⟨i,hi⟩ := (b.transfer (R := R) e he).identifies (T.coinvariants hp ha)
  have hy := hc hp ha
  let j := f.model _ hy
  refine u.presents.mpr ⟨(f.cw _).mp hy,i.trans j.e,fun g y ↦ ?_⟩
  change R.space at y
  change j.e (i (R.after.val g • full R.Ω R.input g y)) = _
  refine (congrArg j.e (map_smul i (R.after.val g) (full R.Ω R.input g y))).trans ?_
  refine (congrArg (fun b ↦ j.e (R.after.val g • b)) (hi g y)).trans ?_
  rw [← hf]
  exact j.comm _ _

end OscillatorModel

end BMSZ.Theory
