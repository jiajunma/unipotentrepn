import CombUnipotent.Cartans.RealMatrixPacketScalar

/-! # A test at a single regular weight for each generator -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

open RealTorus.Coherent System
variable {G L V : Type} [Group G] [AddCommGroup L] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) {P : System L V} {A : Coset T.ambient L}
  (D : P.Invariant A) (b : Basis T.Space ℂ P.space) (r : T.C → ℕ) (ν : L)

def lower (x : T.Space) := {y : T.Space | r y.1 < r x.1}

def values : P.space →ₗ[ℂ] V := (P.block ν).subtype ∘ₗ P.evaluation ν

theorem below_zero {x z : T.Space} {F : P.space} (hz : r x.1 ≤ r z.1)
    (hf : F ∈ Submodule.span ℂ (b '' T.lower r x)) : b.repr F z = 0 := by
  change F ∈ LinearMap.ker (b.coord z)
  apply (Submodule.span_le.mpr ?_ : Submodule.span ℂ (b '' T.lower r x) ≤ _) hf
  rintro _ ⟨y,hy,rfl⟩
  have hn : z ≠ y := by rintro rfl; exact (not_lt.mpr hz) hy
  simp [hn]

/-- This comparison takes place in the coefficient space at one regular weight.
It tests no word products and no action on other coherent families. -/
def AtWeight (A : Coset T.ambient L) (w : T.ambient) :=
  ∀ x, (b x).val (A.act w⁻¹ ν) - T.scalar w x • (b (T.shift w x)).val ν ∈
    Submodule.span ℂ ((fun y ↦ (b y).val ν) '' T.lower r x)

theorem lift_test (hi : Function.Injective (P.evaluation ν)) {w : T.ambient}
    (h : T.AtWeight b r ν A w) (x : T.Space) :
    continuation D w (b x) - T.scalar w x • b (T.shift w x) ∈
      Submodule.span ℂ (b '' T.lower r x) := by
  have he : Function.Injective (values (P := P) ν) :=
    fun _ _ hv ↦ hi (Subtype.ext hv)
  have hm : values ν (continuation D w (b x) - T.scalar w x • b (T.shift w x)) ∈
      Submodule.map (values ν) (Submodule.span ℂ (b '' T.lower r x)) := by
    rw [Submodule.map_span, Set.image_image]
    exact h x
  obtain ⟨F,hF,hv⟩ := Submodule.mem_map.mp hm
  exact he hv ▸ hF

theorem test_at_weight (hi : Function.Injective (P.evaluation ν)) {w : T.ambient}
    (h : T.AtWeight b r ν A w) : T.Test (continuation D) b r w := by
  have he (x z : T.Space) (hz : r x.1 ≤ r z.1) :
      T.entry (continuation D) b w x z =
      T.scalar w x * (b.repr (b (T.shift w x)) z) := by
    have hh := T.below_zero b r hz (T.lift_test D b r ν hi h x)
    rw [map_sub, map_smul, sub_apply, sub_eq_zero, smul_apply, smul_eq_mul] at hh
    exact hh
  constructor
  · intro x z hz hn
    rw [he x z hz]
    simp [hn]
  · intro x
    rw [leading, he x (T.shift w x) le_rfl]
    simp

theorem decomposition_at_weight (hi : Function.Injective (P.evaluation ν))
    {S : Set T.ambient} (hS : Subgroup.closure S = ⊤)
    (ht : ∀ g ∈ S, T.AtWeight b r ν A g) :
    T.InducedDecomposition (continuation D) :=
  (T.generatorTests (continuation D) b r hS
    (fun g hg ↦ T.test_at_weight D b r ν hi (ht g hg))).decomposition

end BMSZ.Counting.Cartans.OrbitTable
