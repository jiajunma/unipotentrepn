import CombUnipotent.Homogeneous.PaintingDescent

/-! # Recovery in the symplectic and metaplectic families without a rank cutoff -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

open Counting Construction DualPart

variable (hb : Realizes C b) (hi : OrbitInput xs (Counting.root b))
  (hk : p.kind = b) (hs : C.gradingSignature = p.sign)
  {e : Fin 2} (he : e.val < twists xs b)

variable {q : Paint xs} (hk' : q.kind = b) (hs' : C.gradingSignature = q.sign) {f : Fin 2}
  (ho : b = .B ∨ b = .D ∧ xs ≠ [])

open _root_.Quaternionic
variable (hm : b = .C ∨ b = .M)

def selectionBit : Paint xs → Fin 2
  | .plain _ w .. => w.epsilon
  | .symp .. | .orth .. => 0

include hk hm in
theorem symplectic_plain :
    ∃ n : Node xs, p = Theory.ordinaryPaint n ∧ (n.t.γ = .C ∨ n.t.γ = .M) := by
  cases p with
  | plain τ w h ht =>
    refine ⟨⟨τ,w,h,ht⟩,rfl,?_⟩
    change τ.γ = .C ∨ τ.γ = .M
    subst b
    cases hg : τ.γ <;> simp [Paint.kind,hg,ordinary] at hm ⊢
  | symp | orth => subst b; simp [Paint.kind] at hm

include hk hk' hm in
theorem symplectic_recovery (h : p.cycle = q.cycle) :
    (descendedPaint p).sign = (descendedPaint q).sign ∧ selectionBit p = selectionBit q := by
  obtain ⟨u,rfl,hu⟩ := symplectic_plain hk hm
  obtain ⟨v,rfl,_⟩ := symplectic_plain hk' hm
  have hg := Node.same_symp hu
    (show ordinary u.t.γ = ordinary v.t.γ from hk.trans hk'.symm)
  have hv := v.mem
  rw [← hg] at hv
  exact prop_11_17_b u.valid hu u.mem hv u.t.isDescent_descended v.t.isDescent_descended h

end BMSZ.Homogeneous
