import CombUnipotent.Cartans.RealMatrixPacketTurns

/-! # Rescaling the standard basis by chamber products -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G : Type} [Group G] (T : OrbitTable G) (D : T.Chambers)
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (b : Basis T.Space ℂ V) (r : T.C → ℕ)

def rescale : Basis T.Space ℂ V :=
  b.unitsSMul (fun x ↦ ⟨T.mark D x,T.mark D x,T.mark_sq D x,T.mark_sq D x⟩)

theorem rescale_apply (x : T.Space) : T.rescale D b x = T.mark D x • b x := by
  rw [rescale, Basis.unitsSMul_apply, Units.smul_def]

theorem rescale_twice (x : T.Space) : T.rescale D (T.rescale D b) x = b x := by
  rw [T.rescale_apply,T.rescale_apply,smul_smul,T.mark_sq,one_smul]

theorem rescale_lower (x : T.Space) :
    T.previous (T.rescale D b) r x = T.previous b r x := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [T.rescale_apply]
    exact Submodule.smul_mem _ _ (T.previous_mem b r hy)
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [← T.rescale_twice D b y,T.rescale_apply]
    exact Submodule.smul_mem _ _ (T.previous_mem (T.rescale D b) r hy)

def DirectionStep (g : G) : Prop :=
  ∀ x, ρ g (b x) - (-1 : ℂ) ^ T.turns D (T.incl g) x • b (T.shift (T.incl g) x) ∈
    T.previous b r x

theorem adjustment (w : T.ambient) (x : T.Space) :
    T.mark D x * (-1 : ℂ) ^ T.turns D w x = T.scalar w x * T.mark D (T.shift w x) := by
  rw [T.turns_scalar,mul_comm (T.mark D x),mul_assoc,T.mark_sq,mul_one]

theorem normalize {g : G} (h : T.DirectionStep D ρ b r g) :
    T.IntegralStep ρ (T.rescale D b) r g := by
  intro x
  rw [T.rescale_apply,T.rescale_apply,T.rescale_lower,map_smul,smul_smul,
    ← T.adjustment,← smul_smul,← smul_sub]
  exact Submodule.smul_mem _ _ (h x)

theorem denormalize {g : G} (h : T.IntegralStep ρ b r g) :
    T.DirectionStep D ρ (T.rescale D b) r g := by
  intro x
  rw [T.rescale_apply,T.rescale_apply,T.rescale_lower,map_smul,smul_smul,
    T.turns_scalar,mul_right_comm _ (T.mark D x),
    mul_assoc (T.scalar _ x) (T.mark D (T.shift _ x)),T.mark_sq,mul_one,
    mul_comm _ (T.mark D x),← smul_smul,← smul_sub]
  exact Submodule.smul_mem _ _ (h x)

end BMSZ.Counting.Cartans.OrbitTable
