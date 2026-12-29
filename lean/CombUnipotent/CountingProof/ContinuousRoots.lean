import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-! # Continuous square roots along families of paths

Lift a family of nonvanishing functions starting at one. The parameter
space need not be connected. Uniqueness requires connectedness only
along each individual path.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open scoped unitInterval

abbrev Nonzero := {z : ℂ // z ≠ 0}

def squaring (z : Nonzero) : Nonzero := ⟨z.val ^ 2, pow_ne_zero _ z.property⟩

theorem squaring_cover : IsCoveringMap squaring :=
  isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)

theorem roots_exist {A : Type*} [TopologicalSpace A] (f : I × A → ℂ) (hc : Continuous f)
    (hn : ∀ u, f u ≠ 0) (h0 : ∀ a, f (0, a) = 1) :
    ∃ r : I × A → ℂ, Continuous r ∧ (∀ u, r u ^ 2 = f u) ∧ (∀ a, r (0, a) = 1) := by
  let H : C(I × A, Nonzero) := ⟨fun u ↦ ⟨f u, hn u⟩, hc.subtype_mk _⟩
  let e : C(A, Nonzero) := .const A ⟨1, one_ne_zero⟩
  have he (a : A) : H (0, a) = squaring (e a) := Subtype.ext ((h0 a).trans (one_pow 2).symm)
  let r := squaring_cover.liftHomotopy H e he
  refine ⟨fun u ↦ (r u).val, continuous_subtypeVal.comp r.continuous, ?_, ?_⟩
  · intro u
    exact congrArg Subtype.val (congrFun (squaring_cover.liftHomotopy_lifts H e he) u)
  · intro a
    exact congrArg Subtype.val (squaring_cover.liftHomotopy_zero H e he a)

theorem roots_unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {r t : A → ℂ} (hr : Continuous r) (ht : Continuous t)
    (hn : ∀ a, r a ≠ 0) (he : ∀ a, r a ^ 2 = t a ^ 2) (a : A) (ha : r a = t a) :
    r = t := by
  have hk (b : A) : t b ≠ 0 := fun h ↦ pow_ne_zero 2 (hn b) (by rw [he, h, zero_pow (by decide)])
  let f (b : A) : Nonzero := ⟨r b, hn b⟩
  let g (b : A) : Nonzero := ⟨t b, hk b⟩
  have h : f = g := squaring_cover.eq_of_comp_eq (hr.subtype_mk hn) (ht.subtype_mk hk)
    (funext fun b ↦ Subtype.ext (he b)) a (Subtype.ext ha)
  exact funext fun b ↦ congrArg Subtype.val (congrFun h b)

end BMSZ.Counting.Metaplectic
