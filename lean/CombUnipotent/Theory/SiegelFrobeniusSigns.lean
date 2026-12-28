import CombUnipotent.Theory.SiegelFrobeniusQuaternion

/-! # The test characters in all six families, including the genuine square root -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult

variable (P : SiegelProblem) (i : Cases P.s P.xs)

theorem formula (a : P.R.native.K) :
    weight P.family i a =
      (if i.val.2 then Moment.determinant P.R.native.defining.data.rep a.val else 1) *
        (P.family.phase i).large.standard.line.value a.val ^
          (-exponent P.R.sig.kind ((i.val.1.1 : ℤ) - i.val.1.2)) := by
  have he : imbalance (P.family.S i).sig = (i.val.1.1 : ℤ) - i.val.1.2 :=
    congrArg (fun z : Signs ↦ (z.1 : ℤ) - z.2) (P.family.signs i)
  change (P.family.χ i).val a.val * SiegelSeed.vacuum (P.family.d i) a.val = _
  rw [SiegelSeed.compact_value _ (P.family.phase i) a.prop,he,P.twist]
  cases i.val.2 <;> rfl

theorem balanced (hs : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar) (a : P.R.native.K) :
    weight P.family i a =
      if i.val.2 then Moment.determinant P.R.native.defining.data.rep a.val else 1 := by
  have ht : i.val ∈ SectionTen.tests P.s P.xs.sum := i.prop
  have hh : ¬ oddFree P.s := by rcases hs with h|h|h <;> simp [oddFree,h]
  simp only [SectionTen.tests,ite_eq_right hh,Finset.mem_product,Finset.mem_singleton] at ht
  rw [formula,ht.1]
  simp [eqPair,show exponent P.R.sig.kind 0 = 0 by cases P.R.sig.kind <;> rfl]

theorem untwisted (hs : P.s = .B ∨ P.s = .D ∨ P.s = .Cstar ∨ P.s = .Dstar) :
    i.val.2 = false := by
  have ht : i.val ∈ SectionTen.tests P.s P.xs.sum := i.prop
  rcases hs with h|h|h|h <;> simp only [SectionTen.tests,h,oddFree,↓reduceIte,reduceCtorEq,Finset.mem_product,Finset.mem_singleton] at ht
  all_goals exact ht.2

theorem metaplectic (hb : P.s = .B) (a : P.R.native.K) :
    weight P.family i a =
      (P.family.phase i).large.standard.line.value a.val ^
        (-((i.val.1.1 : ℤ) - i.val.1.2)) := by
  rw [formula,untwisted P i (.inl hb),SiegelLift.metaplectic P.family i hb]
  simp [exponent]

theorem symplectic (hd : P.s = .D) (a : P.R.native.K) :
    weight P.family i a = SiegelRankOne.det P.R a ^
      (-(((i.val.1.1 : ℤ) - i.val.1.2) / 2)) := by
  have ha : P.A.sig.kind = .C := by rw [(P.family.d i).src,P.family.kind,hd]; rfl
  have hr : P.R.sig.kind = .C := by
    rcases (P.family.d i).signature.kinds with h|h
    · have := h.2.1
      simp [ActualExtension.orth,ha] at this
    exact h.1.trans ha
  rw [formula,untwisted P i (.inr (.inl hd)),hr,
    (P.family.phase i).large.standard.line.det (.inl hr) _ a.prop]
  simp [exponent,SiegelRankOne.det]

theorem star (hc : P.s = .Cstar) (a : P.R.native.K) :
    weight P.family i a = SiegelRankOne.det P.R a ^
      (-(((i.val.1.1 : ℤ) - i.val.1.2) / 2)) := by
  have hr := SiegelRankOne.large hc i P.family
  rw [formula,untwisted P i (.inr (.inr (.inl hc))),hr,
    (P.family.phase i).large.standard.line.det (.inr hr) _ a.prop]
  simp [exponent,SiegelRankOne.det]

theorem quaternion (hd : P.s = .Dstar) (a : P.R.native.K) : weight P.family i a = 1 := by
  rw [balanced P i (.inr (.inr hd)),untwisted P i (.inr (.inr (.inr hd)))]
  rfl

end BMSZ.Theory.SiegelFrobenius
