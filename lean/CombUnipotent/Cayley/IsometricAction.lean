import CombUnipotent.Cayley.Summation

/-! # The form and Cartan tests for independent actions on the multiplicities -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C} {s : Analysis.Kind}
open scoped TensorProduct
variable [FiniteDimensional ℂ V] (hs : RowType C s 0)
variable {a : V ≃ₗ[ℂ] V} {g : Family t} (ha : Acts a g)

include ha

include hs in
theorem Acts.intertwines : Respects t t a := by
  intro b
  apply induction hs t (P := fun x ↦ t.hom b (a x) = a (t.hom b x))
  · intro n f u
    rw [ha,(g n f).prop b u,f.prop b u,ha]
  · simp
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]

theorem Acts.preserves (h : a ∈ C.isometryGroup) (n : ℕ) :
    g n ∈ (row t hs n).isometryGroup := by
  intro f q
  let x : Std n := bin 0
  have hz : (space n).B ((space n).L x) ((space n).J x) ≠ 0 := by
    intro he
    have := (space n).pos x (bin_ne _)
    simp [he] at this
  apply mul_right_cancel₀ hz
  rw [← (row_spec t hs n).form,← (row_spec t hs n).form,← ha,← ha,h]

theorem Acts.form (h : ∀ n, g n ∈ (row t hs n).isometryGroup) :
    a ∈ C.isometryGroup := by
  apply induction hs t (P := fun x ↦ ∀ y, C.B (a x) (a y) = C.B x y)
  · intro n f u
    apply induction hs t (P := fun y ↦ C.B (a (f.val u)) (a y) = C.B (f.val u) y)
    · intro m q v
      rw [ha,ha]
      by_cases he : n = m
      · subst m
        rw [(row_spec t hs n).form,(row_spec t hs n).form,h]
      rw [orthogonal hs he,orthogonal hs he]
    · simp
    intro y z hy hz
    rw [map_add,map_add,map_add,hy,hz]
  · simp
  intro x y hx hy z
  rw [map_add,LinearMap.BilinForm.add_left,LinearMap.BilinForm.add_left,hx,hy]

theorem Acts.preserves_L (h : ∀ x, C.L (a x) = a (C.L x)) (n : ℕ) :
    ∀ f, (row t hs n).L (g n f) = g n ((row t hs n).L f) := by
  intro f
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  have he := h (f.val ((space n).L ((space n).d • u)))
  rw [ha,(row_spec t hs n).cartan,(row_spec t hs n).cartan,ha,
    ClassicalSpace.L_sq,smul_smul,ClassicalSpace.d_sq,one_smul] at he
  exact he

theorem Acts.cartan (h : ∀ n f, (row t hs n).L (g n f) = g n ((row t hs n).L f)) :
    ∀ x, C.L (a x) = a (C.L x) := by
  apply induction hs t (P := fun x ↦ C.L (a x) = a (C.L x))
  · intro n f u
    rw [ha,(row_spec t hs n).cartan,h,(row_spec t hs n).cartan,ha]
  · simp
  intro x y hx hy
  rw [map_add,map_add,map_add,map_add,hx,hy]

theorem Acts.complexK : a ∈ C.complexK ↔ ∀ n, g n ∈ (row t hs n).complexK :=
  ⟨fun h n ↦ ⟨ha.preserves hs h.1 n,ha.preserves_L hs h.2 n⟩,
    fun h ↦ ⟨ha.form hs (fun n ↦ (h n).1),ha.cartan hs fun n ↦ (h n).2⟩⟩

end St

end BMSZ.Cayley
