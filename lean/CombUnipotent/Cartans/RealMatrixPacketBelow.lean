import CombUnipotent.Cartans.RealMatrixPacketLeading

/-! # Leading coefficients modulo lower levels for integral continuation -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (ρ : Representation ℂ G V)
  (b : Basis T.Space ℂ V) (r : T.C → ℕ)

def previous (x : T.Space) := Submodule.span ℂ (b '' T.lower r x)

/-- Compares only integral operators. It requires no extension to the full group. -/
def IntegralStep (g : G) : Prop :=
  ∀ x, ρ g (b x) - T.scalar (T.incl g) x • b (T.shift (T.incl g) x) ∈ T.previous b r x

theorem previous_mem {x y : T.Space} (h : r y.1 < r x.1) : b y ∈ T.previous b r x :=
  Submodule.subset_span ⟨y,h,rfl⟩

theorem previous_le {x y : T.Space} (h : r y.1 ≤ r x.1) :
    T.previous b r y ≤ T.previous b r x :=
  Submodule.span_mono (Set.image_mono (fun _ hz ↦ lt_of_lt_of_le hz h))

theorem previous_stable {g : G} (h : T.IntegralStep ρ b r g) (x : T.Space) :
    T.previous b r x ≤ (T.previous b r x).comap (ρ g) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  have hs : b (T.shift (T.incl g) y) ∈ T.previous b r x := T.previous_mem b r hy
  have hd := T.previous_le b r (le_of_lt hy) (h y)
  exact ((T.previous b r x).sub_mem_iff_left ((T.previous b r x).smul_mem _ hs)).mp hd

theorem integral_one : T.IntegralStep ρ b r 1 := by
  intro x
  simp [T.scalar_one, T.shift_one]

theorem integral_mul {g h : G} (hg : T.IntegralStep ρ b r g) (hh : T.IntegralStep ρ b r h) :
    T.IntegralStep ρ b r (g*h) := by
  intro x
  have hm : ρ g (ρ h (b x) - T.scalar (T.incl h) x • b (T.shift (T.incl h) x)) ∈
      T.previous b r x := T.previous_stable ρ b r hg x (hh x)
  rw [map_sub,map_smul] at hm
  have hd := (T.previous b r x).smul_mem (T.scalar (T.incl h) x)
    (hg (T.shift (T.incl h) x))
  rw [smul_sub,smul_smul,mul_comm] at hd
  rw [map_mul, map_mul, T.scalar_mul, T.shift_mul]
  have he := (T.previous b r x).add_mem hm hd
  rw [sub_add_sub_cancel] at he
  exact he

theorem integral_generated [Finite G] {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hs : ∀ g ∈ S, T.IntegralStep ρ b r g) (g : G) : T.IntegralStep ρ b r g :=
  generators_induction hS _ hs (T.integral_one ρ b r) (fun _ _ ↦ T.integral_mul ρ b r) g

end BMSZ.Counting.Cartans.OrbitTable
