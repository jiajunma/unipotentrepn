import CombUnipotent.Cartans.RealMatrixPacketTriangular

/-! # Returning coefficients from the stabilizer generators alone -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (σ : Representation ℂ T.ambient V)
  (b : Basis T.Space ℂ V) (r : T.C → ℕ)

/-- A triangular action on generators of the full cross group, and diagonal entries
at the identity cosets for generators of the stabilizers. -/
structure GeneratorRules where
  steps : Set T.ambient
  generates : Subgroup.closure steps = ⊤
  lower : ∀ g ∈ steps, T.TriangularAt σ b r g
  tests (i : T.C) : Set (T.stab i)
  covers (i : T.C) : Subgroup.closure (tests i) = ⊤
  diagonal (i : T.C) (k : T.stab i) : k ∈ tests i →
    T.entry σ b k.val (T.start i) (T.start i) = T.sign i k

def leading (w : T.ambient) (x : T.Space) := T.entry σ b w x (T.shift w x)

theorem leading_one (x : T.Space) : T.leading σ b 1 x = 1 := by
  rw [leading, shift_one]
  simp [entry]

namespace GeneratorRules

variable {T σ b r} (D : T.GeneratorRules σ b r)

include D

theorem triangular (w : T.ambient) : T.TriangularAt σ b r w :=
  generators_induction D.generates (T.TriangularAt σ b r) D.lower (T.triangular_one σ b r)
    (fun _ _ ↦ T.triangular_mul σ b r) w

theorem leading_mul (g h : T.ambient) (x : T.Space) :
    T.leading σ b (g*h) x = T.leading σ b g (T.shift h x) * T.leading σ b h x := by
  unfold leading
  rw [shift_mul]
  exact T.entry_mul σ b r (D.triangular g) (D.triangular h)
    (x := x) (z := T.shift g (T.shift h x)) le_rfl

theorem leading_ne (g : T.ambient) (x : T.Space) : T.leading σ b g x ≠ 0 := by
  have he := D.leading_mul g⁻¹ g x
  intro h
  rw [inv_mul_cancel, leading_one, h, mul_zero] at he
  exact one_ne_zero he

theorem base_sign (i : T.C) (k : T.stab i) :
    T.leading σ b k.val (T.start i) = T.sign i k := by
  refine generators_induction (D.covers i)
    (fun a ↦ T.leading σ b a.val (T.start i) = T.sign i a) ?_ ?_ ?_ k
  · intro a ha
    rw [leading, shift_base]
    exact D.diagonal i a ha
  · rw [Subgroup.coe_one, leading_one, map_one]
  · intro a d ha hd
    rw [Subgroup.coe_mul, D.leading_mul, shift_base, ha, hd, map_mul]

theorem returning {g : T.ambient} {x : T.Space} {k : T.stab x.1}
    (h : (T.row x.1).line.Returns x.2 g k) : T.leading σ b g x = T.sign x.1 k := by
  let u : T.ambient := x.2.out
  have hu : T.shift u (T.start x.1) = x := T.shift_out x
  have he : g * u = u * k.val := h.symm
  have hm := congrArg (fun w ↦ T.leading σ b w (T.start x.1)) he
  rw [D.leading_mul, D.leading_mul, hu, shift_base, D.base_sign, mul_comm _ (T.sign _ _)]
    at hm
  exact mul_right_cancel₀ (D.leading_ne _ _) hm

end GeneratorRules

end BMSZ.Counting.Cartans.OrbitTable
