import CombUnipotent.Theory.GoodIntegralOscillatorTubeComplete

/-! # Evenness of the common grade in the C-star row -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical
open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open Fischer Fischer.Skew

/-- Evenness follows from the source and the intermediate signature, including truncated subtraction. -/
theorem skew_even {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    (F : Family A U R s xs q) (k : Cases s xs)
    (hc : s = .Cstar) :
  (q.1 + q.2 + kappa s xs.sum (q.1 + q.2)) % 2 = 0 := by
  subst s
  have ha : A.sig.kind = .Dstar := by
    exact (F.d k).src.trans (congrArg Kind.dual (F.kind k))
  have hv := A.sig.valid
  rw [ha] at hv
  have hgrade : A.sig.p = A.sig.q := hv
  have hp1 : A.sig.p = q.1 := congrArg Prod.fst F.source
  have hp2 : A.sig.q = q.2 := congrArg Prod.snd F.source
  have hq : q.1 = q.2 := hp1.symm.trans (hgrade.trans hp2)
  have hk := k.property
  change k.val ∈ (signatures .Cstar xs.sum) ×ˢ ({false} : Finset Bool) at hk
  obtain ⟨hi, _⟩ := Finset.mem_product.mp hk
  obtain ⟨hs, hp⟩ := mem_signatures.mp hi
  have hb := hp rfl
  change k.val.1.1 % 2 = 0 ∧ k.val.1.2 % 2 = 0 at hb
  obtain ⟨hb1, hb2⟩ := hb
  have hN : xs.sum % 2 = 0 := by omega
  have hQ : (q.1 + q.2) % 2 = 0 := by omega
  change (q.1 + q.2 + (xs.sum - (q.1 + q.2))) % 2 = 0
  omega

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
