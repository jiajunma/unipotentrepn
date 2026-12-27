import CombUnipotent.Analysis.IntegralCycle
import CombUnipotent.MYD.DoubleFormula

/-!
# Detecting equality on marked cycles in Construction §10.2

No effectiveness is assumed of the original virtual source. The first
output is effective, and each quotient bounds its own cycle by the
corresponding formula. Strict positivity comes from Lemma 10.4.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

variable {s : Kind} {xs : DualPart} {p q : Signs} {v w x : MarkedCycle}

/-- Total weak multiplicity, insensitive to markings. -/
def total := IntegralCycle.degree.comp forget

@[simp] theorem total_generator (X : ILS) : total (generator X) = 1 := by
  rw [total,LinearMap.comp_apply,forget_generator,IntegralCycle.degree_basis]

theorem total_pos (h : 0 < w) : 0 < total w := by
  nth_rw 1 [← expansion w]
  rw [map_sum]
  refine Finset.sum_pos ?_ (Finsupp.support_nonempty_iff.mpr h.ne')
  intro y hy
  have hp := support_positive h.le hy
  rw [map_zsmul]
  obtain ⟨_,X,rfl⟩ := y
  change 0 < w X.marked • total (generator X)
  rwa [total_generator,smul_eq_mul,mul_one]

theorem total_strict : StrictMono total := by
  intro x y h
  have hp := total_pos (sub_pos.mpr h)
  rwa [map_sub,sub_pos] at hp

/-- Second stage with the actual doubled complex orbit. -/
def secondMap (s : Kind) (xs : DualPart) (q p : Signs) :=
  formula s.dual (doubledOrbit s xs (q.1+q.2)) p (finalSig s xs q)

/-- The two cycle inequalities (10.3) and (10.4) and effectiveness
of the first cycle. -/
structure Bounds (s : Kind) (xs : DualPart) (q p : Signs) (v w x : MarkedCycle) : Prop where
  nonneg : 0 ≤ w
  first : w ≤ formula s xs q p v
  second : x ≤ secondMap s xs q p w

theorem Bounds.compare (b : Bounds s xs q p v w x)
    (h : Good s xs (q.1+q.2)) (hs : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) (hq : RowOK s.dual q) (hp : p.1+p.2 = xs.sum) (hr : RowOK s p)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q) :
    x ≤ secondMap s xs q p (formula s xs q p v) ∧
    (total x = IntegralCycle.degree (twiceFormula s xs q p v) →
      w = formula s xs q p v ∧ x = secondMap s xs q p w) := by
  rcases b.first.eq_or_lt with he|hlt
  · refine ⟨b.second.trans_eq (congrArg _ he),?_⟩
    intro ht
    change total x = total (secondMap s xs q p (formula s xs q p v)) at ht
    rw [← he] at ht
    exact ⟨he,b.second.eq_or_lt.resolve_right fun hlt ↦ (total_strict hlt).ne ht⟩
  · have hpos := (lemma_10_4_formula h hs hn hq hp hr hv (sub_pos.mpr hlt)
      (sub_le_self _ b.nonneg)).1
    change 0 < secondMap s xs q p (formula s xs q p v - w) at hpos
    rw [map_sub,sub_pos] at hpos
    have ht := b.second.trans_lt hpos
    exact ⟨ht.le,fun he ↦ False.elim ((total_strict ht).ne he)⟩

end BMSZ.Analysis.SectionTen
