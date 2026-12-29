import CombUnipotent.LeviExtension.BaseMatrix

/-! # Coordinates and fibres of the base of the semisimple family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open MeasureTheory

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}


/-- Matrix entries of the orbit in the bilinear pairing. -/
def entry (s : Cover G Q) (a : End ℂ V) (i : V × V) (g : G) :=
  Q.B (a (s.rep g⁻¹ i.1)) (s.rep g⁻¹ i.2)

theorem entry_conj (s : Cover G Q) (a : End ℂ V) (i : V × V) (g : G) :
    entry s a i g = Q.B ((s.rep g).conj a i.1) i.2 := by
  rw [entry,← (s.compact g).1 _ _,map_inv,LinearEquiv.conj_apply_apply]
  change Q.B _ (s.rep g ((s.rep g).symm i.2)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem entry_matrix [FiniteDimensional ℂ V] (s : Cover G Q) (a : End ℂ V) (i : V × V) :
    MatrixMap s (entry s a i) := by
  let u (x : V) : End ℂ V →ₗ[ℂ] V :=
    { toFun := fun A ↦ A x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := (MatrixMap.matrix s).inv
  exact MatrixMap.pair Q.B ((h.post (u i.1)).post a) (h.post (u i.2))

theorem entry_left (s : Cover G Q) (a : End ℂ V) (k g : G) (i : V × V) :
    entry s a i (k⁻¹*g) = entry s a (s.rep k i.1,s.rep k i.2) g := by
  rw [entry,mul_inv_rev,inv_inv,map_mul]
  rfl

theorem entry_star (s : Cover G Q) (a : End ℂ V) (ha : ∀ x, Q.J (a x) = a (Q.J x))
    (k : s.realCompact) (i : V × V) :
    star (entry s a i k.val) = entry s a (Q.J i.1,Q.J i.2) k.val := by
  have h : ∀ x, Q.J (s.rep k.val⁻¹ x) = s.rep k.val⁻¹ (Q.J x) :=
    (k⁻¹ : s.realCompact).prop.1.2
  rw [entry,entry]
  change star (Q.B _ _) = Q.B (a (s.rep k.val⁻¹ (Q.J i.1))) (s.rep k.val⁻¹ (Q.J i.2))
  rw [← h,← h,← ha,Q.B_J]
  rfl

theorem entries_equal (s : Cover G Q) (a : End ℂ V) (x y : G) :
    (∀ i, entry s a i x = entry s a i y) ↔ (s.rep x).conj a = (s.rep y).conj a := by
  simp only [entry_conj]
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    apply sub_eq_zero.mp
    apply Q.nondegenerate.1
    intro w
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact h (v,w)
  · exact fun h i ↦ by rw [h]

/-- The entire stabilizer in the cover, including its matrix kernel. -/
def fixes (s : Cover G Q) (a : End ℂ V) (h : G) : Prop :=
  ∀ v, a (s.rep h v) = s.rep h (a v)

theorem orbit_fibre (s : Cover G Q) (a : End ℂ V) (x y : G) :
    (s.rep x).conj a = (s.rep y).conj a ↔ fixes s a (x⁻¹*y) := by
  rw [fixes,map_mul,map_inv]
  change _ ↔ ∀ v, a ((s.rep x).symm (s.rep y v)) = (s.rep x).symm (s.rep y (a v))
  constructor
  · intro h v
    have hv := DFunLike.congr_fun h (s.rep y v)
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply] at hv
    exact (s.rep x).eq_symm_apply.mpr hv
  · intro h
    apply LinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := (s.rep y).surjective v
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply,h,LinearEquiv.apply_symm_apply]

end BMSZ.Theory.LeviExtension.CompactBase
