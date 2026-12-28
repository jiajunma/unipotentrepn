import CombUnipotent.Theory.SiegelOneMatrix

/-! # One-sided and two-sided translations in the regular action -/

noncomputable section

namespace BMSZ.Theory.SiegelRegular
open Module
open scoped Classical

variable {H : Type} [Group H]
  {U V W : Submodule ℂ (H → ℂ)}

def left (g : H) : End ℂ (H → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun a ↦ g*a)

def right (g : H) : End ℂ (H → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun a ↦ a*g)

theorem left_apply (g : H) (v : H → ℂ) (a : H) : left g v a = v (g*a) := rfl

theorem right_apply (g : H) (v : H → ℂ) (a : H) : right g v a = v (a*g) := rfl

theorem commute (g k : H) (v : H → ℂ) : left g (right k v) = right k (left g v) := by
  ext a
  simp only [left_apply,right_apply,mul_assoc]

def Stable (U : Submodule ℂ (H → ℂ)) : Prop := ∀ g v, v ∈ U → left g v ∈ U

def Both (U : Submodule ℂ (H → ℂ)) : Prop :=
  Stable U ∧ ∀ g v, v ∈ U → right g v ∈ U

structure Simple (U : Submodule ℂ (H → ℂ)) : Prop where
  finite : FiniteDimensional ℂ U
  stable : Stable U
  nonzero : U ≠ ⊥
  simple : ∀ W ≤ U, Stable W → W ≠ ⊥ → U ≤ W

structure Full (U : Submodule ℂ (H → ℂ)) : Prop where
  finite : FiniteDimensional ℂ U
  stable : Both U
  nonzero : U ≠ ⊥
  simple : ∀ W ≤ U, Both W → W ≠ ⊥ → U ≤ W

def orbit (U : Submodule ℂ (H → ℂ)) : Submodule ℂ (H → ℂ) :=
  ⨆ k : H, U.map (right k)

theorem translated (k : H) {v} (hv : v ∈ U) : right k v ∈ orbit U :=
  (le_iSup (fun k : H ↦ U.map (right k)) k) (Submodule.mem_map_of_mem hv)

theorem within (U : Submodule ℂ (H → ℂ)) : U ≤ orbit U := by
  intro v hv
  have he : right 1 v = v := by ext a; rw [right_apply,mul_one]
  exact he ▸ translated 1 hv

theorem generates (h : U ≤ V) (hv : Both V) : orbit U ≤ V := by
  apply iSup_le
  intro k
  rintro _ ⟨v,hm,rfl⟩
  exact hv.2 _ _ (h hm)

end BMSZ.Theory.SiegelRegular
