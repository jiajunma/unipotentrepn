import CombUnipotent.Annihilator.BothVariables

/-!
# The line condition in Counting 3.8

The space of slices makes sense before the assertion of rank one.
It is nonzero and already consists of harmonic homogeneous polynomials.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]


def row (u : R.weyl) (x : B.h) (ν : B.Weight) :=
  Z.numerator P c lam u (Z.order P c lam u) ν x

def rows (u : R.weyl) : Submodule ℂ (B.Weight → ℂ) :=
  Submodule.span ℂ (Set.range (Z.row P c lam u))

theorem row_mem (u : R.weyl) (x : B.h) : Z.row P c lam u x ∈ Z.rows P c lam u :=
  Submodule.subset_span (Set.mem_range_self _)

theorem row_nonzero (u : R.weyl) : ∃ x ν, Z.row P c lam u x ν ≠ 0 := by
  obtain ⟨ν,hν⟩ := (Z.first P c lam u).2
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hν
  exact ⟨x,ν,hx⟩

theorem rows_ne_bot (u : R.weyl) : Z.rows P c lam u ≠ ⊥ := by
  obtain ⟨x,ν,hx⟩ := Z.row_nonzero P c lam u
  intro h
  have hmem := Z.row_mem P c lam u x
  rw [h,Submodule.mem_bot] at hmem
  exact hx (congrFun hmem ν)

theorem row_power (u : R.weyl) (x : B.h) :
    Z.row P c lam u x ∈ Powers.space ⊤ (Z.order P c lam u) := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  have e : Z.row P c lam u x = ∑ v, (Z.jantzen P c lam u v : ℂ) •
      (⇑(R.weightForm x v) : B.Weight → ℂ)^(Z.order P c lam u) := by
    funext ν
    rw [row,Z.eq_3_10,Finset.sum_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Powers.pure Submodule.mem_top _)

/-- The factors in 3.8 at their common degree, with both nonvanishing
conditions and the two integral groups in their respective variables. -/
def Factors (u : R.weyl) (l : B.h → ℂ) (p : B.Weight → ℂ) : Prop :=
  l ≠ 0 ∧ p ≠ 0 ∧ l ∈ Powers.space ⊤ (Z.order P c lam u) ∧
    p ∈ Powers.space ⊤ (Z.order P c lam u) ∧
    Harmonic (R.onPoint (u.val lam)) l ∧ Harmonic (R.onWeight lam) p ∧
    ∀ x ν, Z.row P c lam u x ν = l x * p ν

theorem separate (u : R.weyl) (x : B.h) (μ : B.Weight)
    (hn : Z.row P c lam u x μ ≠ 0)
    (h : Z.rows P c lam u ≤ ℂ ∙ Z.row P c lam u x) :
    Z.Factors P c lam u ((Z.row P c lam u x μ)⁻¹ •
      Z.numerator P c lam u (Z.order P c lam u) μ) (Z.row P c lam u x) := by
  refine ⟨fun h ↦ ?_,fun h ↦ hn (congrFun h μ),
    Submodule.smul_mem _ _ (Z.matrix_power P c lam _ _ _), Z.row_power P c lam u x,
    (Z.harmonic_left P c lam u μ).smul _, Z.harmonic_right P c lam u x,?_⟩
  · have he : (Z.row P c lam u x μ)⁻¹ * Z.row P c lam u x μ = 0 := congrFun h x
    exact one_ne_zero ((inv_mul_cancel₀ hn).symm.trans he)
  intro y ν
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (h (Z.row_mem P c lam u y))
  change Z.row P c lam u y ν =
    ((Z.row P c lam u x μ)⁻¹ * Z.row P c lam u y μ) * _
  rw [← ha,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm,inv_mul_cancel₀ hn,mul_one]

theorem rows_eq (u : R.weyl) {l p} (h : Z.Factors P c lam u l p) :
    Z.rows P c lam u = ℂ ∙ p := by
  obtain ⟨hl,_,_,_,_,_,e⟩ := h
  have he (x : B.h) : Z.row P c lam u x = l x • p := funext (e x)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨_,(he x).symm⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hl
  have hv := Z.row_mem P c lam u x
  rw [he] at hv
  rw [Submodule.span_singleton_le_iff_mem]
  exact (Submodule.smul_mem_iff _ hx).mp hv

/-- No cell-theoretic line assertion has been used in this reduction. -/
theorem factor_iff (u : R.weyl) :
    (∃ l p, Z.Factors P c lam u l p) ↔
      ∃ p, Z.rows P c lam u ≤ ℂ ∙ p := by
  constructor
  · rintro ⟨l,p,h⟩
    exact ⟨p,(Z.rows_eq P c lam u h).le⟩
  rintro ⟨p,hp⟩
  obtain ⟨x,μ,hn⟩ := Z.row_nonzero P c lam u
  refine ⟨_,_,Z.separate P c lam u x μ hn (hp.trans ?_)⟩
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hp (Z.row_mem P c lam u x))
  have h : a ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at ha
    exact hn (congrFun ha.symm μ)
  rw [Submodule.span_singleton_le_iff_mem,← ha]
  exact Submodule.mem_span_singleton.mpr ⟨a⁻¹,inv_smul_smul₀ h p⟩

end Standards
end BMSZ.Counting.Continuation.AV
