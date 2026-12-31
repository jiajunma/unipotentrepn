import CombUnipotent.Theory.BadFactor
import CombUnipotent.Theory.SplitMap

/-! # Derive the count and bijection for the bad factor from scoped packets -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

variable {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
    {s : Kind} {xs : DualPart} {h : DualOrbit xs (root s)}
    {L : A.Linear} {B R S : Type}

namespace BadFactor

/-- The residual factor is the trivial group, including SO(0,1).
All four rank-zero counts are reductions of the verified algorithm. -/
theorem origin (s : Kind) : goodCount [] (kind s) (base s) = 1 := by
  cases s <;> decide +kernel

theorem count (h : DualOrbit xs (root s)) :
    Counting.count (rows xs s) (kind s) (sign xs s) .I =
      Nat.card (Bad.Paint (badDiagram h) s) := by
  rw [Counting.count_eq (dual h),mixedCount,ite_eq_left (relevant h),
    (split h).1,(split h).2,residual h,origin,mul_one]
  have he := Bad.lemma_9_2 h.gl_sorted (Bad.valid_gl h)
  rw [show Nat.card (Bad.Paint (badDiagram h) s) = Bad.glCount (bad xs s) s
    from he.1.trans he.2]
  cases s <;> rfl

/-- Changing the orientation in positive very even quaternionic
dimension kills the packet. At rank zero there is no such exclusion. -/
theorem other (h : DualOrbit xs (root s)) :
    Counting.count (rows xs s) (kind s) (sign xs s) .II =
      if kind s = .Dstar ∧ bad xs s ≠ [] then 0 else Nat.card (Bad.Paint (badDiagram h) s) := by
  have he : Exceptional (rows xs s) (kind s) ↔ kind s = .Dstar ∧ bad xs s ≠ [] := by
    have hn : rows xs s = [] ↔ bad xs s = [] := by
      have hh : (rows xs s).length = ([] ++ bad xs s ++ bad xs s).length :=
        (glRaw_perm _ _).length_eq
      rw [← List.length_eq_zero_iff,hh]
      simp
    rw [Exceptional,(split h).1,ne_eq,hn,and_iff_left rfl]
  rw [← count h,Counting.count_eq (dual h),Counting.count_eq (dual h),
    mixedCount,mixedCount,ite_eq_left (relevant h)]
  have hf := (relevant h).1
  by_cases hb : kind s = .Dstar ∧ bad xs s ≠ []
  · rw [ite_eq_left hb,ite_eq_right]
    exact fun hr ↦ (by cases hr.2 (he.mpr hb))
  · rw [ite_eq_right hb,ite_eq_left ⟨hf,fun hx ↦ (hb (he.mp hx)).elim⟩]

end BadFactor

namespace BadModel
open BadFactor
variable (m : BadModel D h L) {small : L.model.U → B}

/-- The cardinality conclusion of Proposition 9.3 from the first
map identity and the same scoped counting theorem as for the full
group. No upper bound or finite parameter injection is assumed. -/
theorem bijective (hf : m.Factor small)
    (hb : Connected D B (BadFactor.rows xs s) (kind s) (sign xs s) .I) :
    Function.Bijective small := by
  have := hb.finite
  exact m.prop_9_3 hf (hb.count.trans (BadFactor.count h)).le

end BadModel

end BMSZ.Theory
