import CombUnipotent.Theory.OrthogonalCartanParity
import CombUnipotent.Theory.SplitCartan

/-! # The signed Weyl group is exactly the real special normalizer action -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open Analysis (Kind)
variable {s : Kind} {n : ℕ}

def spare (s : Kind) : ℕ := if s = .B then 1 else 0

theorem spare_cases (s : Kind) : spare s = 0 ∨ spare s = 1 := by
  unfold spare
  split <;> simp

theorem criterion (hs : s = .B ∨ s = .C ∨ s = .D) (g : SignedPerm (Fin n)) :
    (spare s = 1 ∨ g ∈ SignedPerm.even _) ↔ g ∈ splitWeyl s n := by
  rcases hs with rfl|rfl|rfl
  · simp [spare,(split_cases n).1]
  · simp [spare,(split_cases n).2.1]
  simp [spare,(split_cases n).2.2.2]

theorem normalizer (hs : s = .B ∨ s = .C ∨ s = .D) (q : Torus n → Torus n) :
    (∃ v : (orthogonal n (n+spare s)).realGroup,
      LinearMap.det v.val.toLinearMap = 1 ∧ CarriesAxis v q) ↔
    ∃ g ∈ splitWeyl s n, ∀ a, q a = pull g a := by
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨g,hg,he⟩ := parity h hv (spare_cases s)
    exact ⟨g,(criterion hs g).mp hg,he⟩
  rintro ⟨g,hg,he⟩
  refine ⟨representative g _,(determinant_one g (spare_cases s)).mpr
    ((criterion hs g).mpr hg),?_⟩
  intro a
  rw [he]
  exact action g a

end BMSZ.Theory.OrthogonalCartan
