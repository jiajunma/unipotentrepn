import CombUnipotent.Theory.MixedParameterKey

/-! # The two central characters at the full partition -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (k : Key)

abbrev model := b.realForm k.witness

theorem rank : (Center.point (Neutral.values k.xs)).length =
    (model b k).base.sig.dim / 2 := by
  rw [← b.rank k.witness,Center.point,Center.point,List.length_map,List.length_map,
    Neutral.values_length,Neutral.values_length,k.size]

def neutral : TypeAPacket.Character (model b k).R :=
  (model b k).hc (Center.point (Neutral.values k.xs)) (rank b k)

/-- The orientation of a very even orbit determines the sign of the
Pfaffian. Keep both choices until the real flag is identified. -/
def character (flip : Bool) : TypeAPacket.Character (model b k).R :=
  if flip then (model b k).F.other (neutral b k) else neutral b k

theorem flip_character (flip : Bool) :
    character b k (!flip) = (model b k).F.other (character b k flip) := by
  cases flip
  · rfl
  · exact ((model b k).F.twice _).symm

theorem evaluation (flip : Bool) (z : (model b k).Z) :
    character b k flip ((model b k).F.inv z) = (model b k).center.character k.xs z := by
  have he := (model b k).eval (Center.point (Neutral.values k.xs)) (rank b k) z
  cases flip
  · exact he
  · exact ((model b k).F.other_inv _ _).trans he

theorem coordinate (flip : Bool) : character b k flip (model b k).F.w ^ 2 =
    if ((model b k).base.sig.kind = .D ∨ (model b k).base.sig.kind = .Dstar) ∧
        k.xs ≠ [] then Pfaffian.value k.xs ^ 2 else 0 := by
  have he : character b k flip (model b k).F.w ^ 2 = neutral b k (model b k).F.w ^ 2 := by
    cases flip
    · rfl
    · exact (congrArg (fun x : ℂ ↦ x^2) ((model b k).F.other_w _)).trans (neg_sq _)
  rw [he,neutral,(model b k).product,(model b k).kind]
  by_cases h : k.witness.s = .D ∨ k.witness.s = .Dstar
  · have hs : (model b k).base.sig.dim = k.xs.sum := by
      rw [model,b.size]
      change k.z.1 + k.z.2 = k.xs.sum
      rw [k.form.dimension]
      change k.s = .D ∨ k.s = .Dstar at h
      rcases h with e|e <;> rw [e] <;> rfl
    have hn : k.xs.sum = 0 ↔ k.xs = [] := by
      refine ⟨fun hz ↦ ?_,fun e ↦ by rw [e,List.sum_nil]⟩
      cases e : k.xs with
      | nil => rfl
      | cons x xs =>
        have hp := k.orbit.positive x (by simp [e])
        rw [e,List.sum_cons] at hz
        omega
    simp only [hs,ne_eq,hn,Pfaffian.value]
  simp [h]

end BMSZ.Theory.MixedParameter
