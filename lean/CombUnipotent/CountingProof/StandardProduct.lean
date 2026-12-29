import CombUnipotent.CountingProof.SplitClass

/-! # Orthogonal products of the standard spaces of Counting §6.1

We add the two Hermitian forms, use the two coordinate inclusions to
compare inertia indices and use regularity to turn both bounds into
equalities. The same calculation applies to the forms obtained from B and J.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis BMSZ.TypeA.Induction Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {q : Bool} {s : Kind}

def pairJ (J : V →ₗ⋆[ℂ] V) (K : W →ₗ⋆[ℂ] W) : V × W →ₗ⋆[ℂ] V × W where
  toFun x := (J x.1, K x.2)
  map_add' _ _ := Prod.ext (map_add J _ _) (map_add K _ _)
  map_smul' c _ := Prod.ext (map_smulₛₗ J c _) (map_smulₛₗ K c _)

def LinearData.product (X : LinearData q V) (Y : LinearData q W) : LinearData q (V × W) where
  J := pairJ X.J Y.J
  square x := Prod.ext (X.square x.1) (Y.square x.2)

namespace UnitaryData

variable (X : UnitaryData V) (Y : UnitaryData W)

def product : UnitaryData (V × W) where
  form := {
    B x y := X.form.B x.1 y.1 + Y.form.B x.2 y.2
    add x y z := by simp [X.form.add, Y.form.add, add_add_add_comm]
    smul a x y := by simp [X.form.smul, Y.form.smul, mul_add]
    herm x y := by simp [X.form.herm, Y.form.herm]
  }
  regular x h := by
    apply Prod.ext
    · apply X.regular
      intro y
      simpa using h (y, 0)
    · apply Y.regular
      intro y
      simpa using h (0, y)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem product_bound (δ : ℝ) :
    (X.product Y).form.index δ ⊤ + X.form.index (-δ) ⊤ + Y.form.index (-δ) ⊤ ≤
      finrank ℂ V + finrank ℂ W := by
  let i := inl ℂ V W
  let j := inr ℂ V W
  have ho : range i ≤ (X.product Y).form.perp (range j) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change X.form.B x 0 + Y.form.B 0 y = 0
    simp
  have hi (v : V) : X.form.val v = (X.product Y).form.val (i v) := by
    simp [Hermitian.val, product, i]
  have hj (w : W) : Y.form.val w = (X.product Y).form.val (j w) := by
    simp [Hermitian.val, product, j]
  have h := Hermitian.orthogonal_bound δ ho le_top le_top
  rw [← Hermitian.pullback _ _ hi, ← Hermitian.pullback _ _ hj, finrank_top,
    finrank_prod] at h
  exact (Nat.le_add_right _ _).trans h

theorem product_indices :
    (X.product Y).form.indices ⊤ = X.form.indices ⊤ + Y.form.indices ⊤ := by
  have hp := X.product_bound Y 1
  have hn := X.product_bound Y (-1)
  rw [neg_neg] at hn
  have h := (X.product Y).dimension
  rw [finrank_prod] at h
  have hx := X.dimension
  have hy := Y.dimension
  simp only [Hermitian.indices, Prod.mk_add_mk, Prod.mk.injEq] at h hx hy ⊢
  omega

end UnitaryData

namespace FormSpace

variable (X : FormSpace s V) (Y : FormSpace s W)

def product : FormSpace s (V × W) where
  B := X.B.compl₁₂ (fst ℂ V W) (fst ℂ V W) + Y.B.compl₁₂ (snd ℂ V W) (snd ℂ V W)
  J := pairJ X.J Y.J
  regular := by
    constructor
    · intro x h
      change ∀ y : V × W, X.B x.1 y.1 + Y.B x.2 y.2 = 0 at h
      exact Prod.ext (X.regular.1 _ fun y ↦ by simpa using h (y, 0))
        (Y.regular.1 _ fun y ↦ by simpa using h (0, y))
    · intro x h
      change ∀ y : V × W, X.B y.1 x.1 + Y.B y.2 x.2 = 0 at h
      exact Prod.ext (X.regular.2 _ fun y ↦ by simpa using h (y, 0))
        (Y.regular.2 _ fun y ↦ by simpa using h (0, y))
  swap x y := by
    change X.B y.1 x.1 + Y.B y.2 x.2 = symmetry s * (X.B x.1 y.1 + Y.B x.2 y.2)
    rw [X.swap, Y.swap, mul_add]
  square x := Prod.ext (X.square x.1) (Y.square x.2)
  real x y := by
    change X.B (X.J x.1) (X.J y.1) + Y.B (Y.J x.2) (Y.J y.2) =
      conj (X.B x.1 y.1 + Y.B x.2 y.2)
    rw [X.real, Y.real, map_add]

def unitary : UnitaryData V := ⟨X.form, X.nonsingular⟩

theorem form_product : (X.product Y).form = (X.unitary.product Y.unitary).form := by
  have ext (Q R : Hermitian (V × W)) (he : Q.B = R.B) : Q = R := by
    cases Q
    cases R
    congr
  apply ext
  funext x y
  exact mul_add _ _ _

theorem product_indices [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    (X.product Y).form.indices ⊤ = X.form.indices ⊤ + Y.form.indices ⊤ := by
  rw [X.form_product]
  exact X.unitary.product_indices Y.unitary

end FormSpace

end BMSZ.Counting.Standard
