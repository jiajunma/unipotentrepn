import CombUnipotent.Analysis.CartanLieGenerator

/-! # The infinitesimal root action and its zero space -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

def bracket (H : Seed C R) (t : Coord R.rank) : Module.End ℂ (Module.End ℂ V) where
  toFun A := A * gen H t - gen H t * A
  map_add' X Y := by simp only [add_mul,mul_add]; abel
  map_smul' c X := by simp [smul_sub]

theorem entry_bracket (H : Seed C R) (t) (X : Module.End ℂ V) (i j) :
    entry H i j (bracket H t X) = ((exponent H t j - exponent H t i : ℝ) : ℂ) *
      entry H i j X := by
  change entry H i j (X * gen H t - gen H t * X) = _
  rw [map_sub,entry_apply,entry_apply,entry_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    gen_basis,map_smul,map_smul,coord_eigen H (gen_basis H t),Complex.ofReal_sub,sub_mul]
  rfl

theorem Acts.bracket_eq (h : Acts H χ A) (t) :
    bracket H t A = (χ t : ℂ) • A := by
  apply entry_ext (H := H)
  intro i j
  rw [entry_bracket,map_smul,smul_eq_mul]
  by_cases he : entry H i j A = 0
  · simp [he]
  rw [((acts_iff.mp h) i j he) t,add_sub_cancel_right]

theorem acts_zero_of_bracket {t} (ht : t ∉ walls R) (h : bracket H t A = 0) :
    Acts H 0 A := by
  refine acts_iff.mpr fun i j hn u ↦ ?_
  have he := congrArg (entry H i j) h
  rw [entry_bracket,map_zero] at he
  have hh := Complex.ofReal_injective
    (((mul_eq_zero.mp he).resolve_right hn).trans Complex.ofReal_zero.symm)
  rw [Pi.zero_apply,zero_add]
  exact axis_eq ht (sub_eq_zero.mp hh) u

theorem entry_gen (H : Seed C R) (v) (i j) :
    entry H i j (gen H v) = if i = j then (exponent H v j : ℂ) else 0 := by
  by_cases h : i = j <;> simp [entry_apply,gen_basis,Module.Basis.coord_apply,h]

/-- A commutator with a split generator cannot have a diagonal component. -/
theorem bracket_gen (H : Seed C R) (t v) (X : Module.End ℂ V)
    (h : bracket H t X = gen H v) : v = 0 := by
  apply (gen_inj H)
  rw [map_zero]
  apply entry_ext (H := H)
  intro i j
  rw [map_zero]
  by_cases he : i = j
  · rw [← h,entry_bracket,he,sub_self,Complex.ofReal_zero,zero_mul]
  simp [entry_gen,he]

theorem root_pos (R : Signature) {t : Coord R.rank} (ht : t ∈ ordered R \ walls R)
    (a : R.Positive) : 0 < R.rootVal t a := by
  obtain ⟨h,hp⟩ := (regular_iff R t).mp ht
  rcases a with ⟨i,(⟨j,(_|_),k⟩|k|k)⟩
  · exact sub_pos.mpr (h _ _ (Finset.mem_Ioi.mp j.property))
  · exact add_pos (hp i) (hp j)
  · exact hp i
  · exact mul_pos (by norm_num : (0:ℝ) < 2) (hp i)

end BMSZ.Analysis.Polar.Lie
