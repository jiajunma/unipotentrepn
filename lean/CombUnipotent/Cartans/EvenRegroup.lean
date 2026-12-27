import CombUnipotent.Cartans.EvenSubgroups

/-! # Regrouping the simultaneous orientation cut at every source index -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Orbit
namespace Restriction
variable {G : Type} [Group G] (T : OrbitTable G) (J : Subgroup T.ambient)
  (h : ∀ g, T.incl g ∈ J)

theorem fibers {K : Type} (π : T.C → K) (k : K) (g : G) :
    (∑ z : (restricted T J h).C with π z.1 = k, (restricted T J h).term z g) =
      ∑ c with π c = k, T.term c g := by
  let := finite T J
  rw [sum_filter,sum_filter]
  change (∑ z : Σ c, Piece T J c, if π z.1 = k then (restricted T J h).term z g else 0) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hc : π c = k
  · simp only [hc,↓reduceIte]
    exact character T J h c g
  · simp [hc]

theorem sources {xs : DualPart} {s : Analysis.Kind} {i : Branch} {z : Signs}
    {ho : DualOrbit xs (root s)} {D : G ≃* integralPair xs s}
    (hs : T.Sources D ho i z) : (restricted T J h).Sources D ho i z := by
  unfold OrbitTable.Sources at hs ⊢
  split
  · next hf =>
    rw [ite_eq_left hf] at hs
    obtain ⟨π,hπ⟩ := hs
    exact ⟨fun x ↦ π x.1,fun k g ↦ (fibers T J h π k g).trans (hπ k g)⟩
  · next hn =>
    rw [ite_eq_right hn] at hs
    exact ⟨fun x ↦ hs.false x.1⟩

end Restriction

end BMSZ.Counting.CartanD
