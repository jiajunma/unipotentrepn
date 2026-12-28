import CombUnipotent.Theory.GoodIntegralOscillatorSkewDegree
import CombUnipotent.Theory.GoodIntegralOscillatorSkewCross

/-! # Highest polynomials on the two-form representation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

variable [LinearOrder ι]

structure Highest (p : Poly (Slot ι)) (χ : Point ι → ℂ) : Prop where
  skew : Alternating p
  raise : ∀ r t : Point ι, r.1 < t.1 → field (row r t) p = 0
  weight : ∀ r : Point ι, field (row r r) p = χ r • p

variable {p : Poly (Slot ι)} {m : Exponents ι} {χ : Point ι → ℂ}

def Pure (m : Exponents ι) := ∀ x, ¬ Pivot x → m x = 0

theorem pure (h : Highest p χ) (hm : Lead Pivot p m) : Pure m := by
  rintro ⟨⟨i,b⟩,⟨j,c⟩⟩ hx
  rcases lt_trichotomy i j with he|he|he
  · exact (incident hm h.skew (t := (j,c)) (u := (i,b)) he.ne'
      (fun d ↦ h.raise (i,d) (j,c) he)).2
  · subst j
    cases b <;> cases c
    · exact killed hm.1 (h.skew.diagonal _)
    · exact False.elim (hx ⟨rfl,rfl,rfl⟩)
    · exact reverse hm h.skew
    exact killed hm.1 (h.skew.diagonal _)
  exact (incident hm h.skew (t := (i,b)) (u := (j,c)) he.ne'
    (fun d ↦ h.raise (j,d) (i,b) he)).1

omit [LinearOrder ι] in
theorem read_degree (h : Pure m) (i : ι) :
    degree m (i,false) = m (diagonal i) := by
  have e (j : Point ι) : ¬ Pivot (j,(i,false)) := by simp [Pivot]
  rw [degree]
  simp_rw [fun j ↦ h _ (e j),Finset.sum_const_zero,add_zero]
  rw [Finset.sum_eq_single_of_mem (i,true) (Finset.mem_univ _) (fun j _ hj ↦ ?_)]
  exact h _ (fun h ↦ hj (Prod.ext h.1.symm h.2.2))

theorem same_lead {q : Poly (Slot ι)} {d : Exponents ι}
    (h : Highest p χ) (hm : Lead Pivot p m) (g : Highest q χ) (hd : Lead Pivot q d) :
    m = d := by
  ext x
  by_cases hx : Pivot x
  · have he : x = diagonal x.1.1 :=
      Prod.ext (Prod.ext rfl hx.2.1) (Prod.ext hx.1.symm hx.2.2)
    rw [he,← read_degree (pure h hm),← read_degree (pure g hd)]
    exact Nat.cast_injective (R := ℂ)
      ((degree_eq hm.1 (h.weight _)).trans (degree_eq hd.1 (g.weight _)).symm)
  rw [pure h hm x hx,pure g hd x hx]

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
