import CombUnipotent.Theory.SiegelTypesMutual

/-! # Separating the two normalized characters on the compact stabilizer -/

noncomputable section

namespace BMSZ.Theory.SiegelTypes
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors)
open SiegelSeed Diagonal.Forms

def extended (g : R.G) : ℂ :=
  if h : g ∈ P.chart.frame.native.large then
    SiegelCharacter.sign P.chart.frame.native ⟨g,h⟩ else 1

theorem sign_on (t : P.chart.frame.native.large) :
    extended P t.val = SiegelCharacter.sign P.chart.frame.native t := by
  rw [extended,dite_eq_left t.prop]

theorem compact_sign (hs : s = .B ∨ s = .D) :
    ∃ t : P.chart.frame.native.large, t.val ∈ R.native.K ∧
      SiegelCharacter.sign P.chart.frame.native t = -1 := by
  let p := P.chart.frame.native
  obtain ⟨t,ht⟩ := SiegelCharacter.sign_exists P hs
  obtain ⟨k,hk,hx,he⟩ := reduce (F.phase P.k).large (nativeFrame p) (extended P) (by
    intro c hc hm
    let v : ℝ → p.large := fun x ↦ ⟨c x,(p.parabolic _).mpr (hm x)⟩
    have hv : Continuous v := hc.subtype_mk _
    have h : extended P ∘ c = SiegelCharacter.sign p ∘ v := funext fun x ↦ sign_on P (v x)
    refine SiegelSeed.constant (f := extended P ∘ c) ?_ ?_
    · rw [h]
      exact (SiegelCharacter.orientation_continuous p.siegel p.paper).comp hv
    intro x
    rw [h,Function.comp_apply,show 4 = 2*2 from rfl,pow_mul,SiegelCharacter.orientation_sq,
      one_pow]) (keeps p t)
  let u : p.large := ⟨k,(p.parabolic _).mpr hx⟩
  exact ⟨u,hk,(sign_on P u).symm.trans (he.symm.trans ((sign_on P t).trans ht))⟩

theorem restrict_injective {i j : Characters s} (h : ∀ t : P.chart.frame.native.large,
    t.val ∈ R.native.K → P.chart.frame.native.char (P.ψ i) t =
      P.chart.frame.native.char (P.ψ j) t) : i = j := by
  by_cases hs : s = .B ∨ s = .D
  · by_contra hn
    obtain ⟨t,hk,ht⟩ := compact_sign P hs
    have he := h t hk
    rw [SiegelCharacter.other P hs hn,SiegelCharacter.twist,MonoidHom.mul_apply,ht] at he
    have : (1:ℂ) = -1 :=
      mul_left_cancel₀ (SiegelFourier.nonzero _ _) ((mul_one _).trans he)
    norm_num at this
  push Not at hs
  exact P.distinct (P.all_single hs.1 hs.2 j (P.natural i))

end BMSZ.Theory.SiegelTypes
