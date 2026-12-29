import CombUnipotent.Homogeneous.SymplecticRecovery

/-! # Proposition 4.13 for the full geometric classes -/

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

theorem orthogonal_star_paint {r : Paint xs} (h : r.kind = .Dstar) :
    ∃ (h : OrbitInput xs .D) (t : ExtD xs), r = .orth h t := by
  cases r with
  | plain τ w _ _ => cases hg : τ.γ <;> simp [Paint.kind,hg,ordinary] at h
  | orth hr t => exact ⟨hr,t,rfl⟩
  | symp => contradiction

theorem orthogonal_star_recovery (h : p.kind = .Dstar) (h' : q.kind = .Dstar)
    (he : p.cycle = q.cycle) : p = q := by
  obtain ⟨hi,t,rfl⟩ := orthogonal_star_paint h
  obtain ⟨_,u,rfl⟩ := orthogonal_star_paint h'
  rw [Paint.cycle,Paint.cycle,markedD_eq,markedD_eq] at he
  have hq := congrArg MYD.forget he
  rw [forget_putMarks,forget_putMarks] at hq
  exact congrArg (Paint.orth hi) ((prop_11_18_D hi).1 hq)

theorem proposition_4_13 (hd : b = .C ∨ b = .M ∨ b = .Dstar)
    (he : plainCycle hb hk hs = plainCycle hb hk' hs') :
    (descendedPaint p).sign = (descendedPaint q).sign ∧
      (b = .C ∨ b = .M → selectionBit p = selectionBit q) := by
  rw [plainCycle_eq_iff] at he
  rcases or_assoc.mpr hd with hm|h
  · have hr := symplectic_recovery hk hk' hm he
    exact ⟨hr.1,fun _ ↦ hr.2⟩
  · rw [orthogonal_star_recovery (hk.trans h) (hk'.trans h) he]
    exact ⟨rfl,fun _ ↦ rfl⟩

end BMSZ.Homogeneous
