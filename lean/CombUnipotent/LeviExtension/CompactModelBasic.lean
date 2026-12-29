import CombUnipotent.Theory.SectionCompactModel

/-! # Evaluation and scalar normalization on compact representatives -/

namespace BMSZ.Theory.LeviExtension
open BMSZ.Theory BMSZ.Theory.InducedUnitary BMSZ.Theory.SmoothInduction MeasureTheory

theorem compact_eval_translate {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {D : Decomposition Q dk} {X : Action H} {Y : Action G}
    (S : Sections D X Y)
    (y : Y.V) (k : K) :
  S.realize (Y.act k y) 1 = S.realize y k := by
  simpa using S.translate k 1 y

theorem compact_eval_overlap {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {D : Decomposition Q dk} {X : Action H} {Y : Action G}
    (S : Sections D X Y)
    (h : Q) (k : K) (e : (h : G) = k) (hδ : D.δ h = 1) (y : Y.V) :
  S.realize (Y.act k y) 1 = X.act (S.levi h) (S.realize y 1) := by
  rw [S.translate, one_mul, ← e]
  simpa [mul_one, hδ, Real.sqrt_one, one_smul] using S.covariance h 1 y

theorem compact_eval_kernel {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {D : Decomposition Q dk} {X : Action H} {Y : Action G}
    (S : Sections D X Y)
    {T : Type} [AddCommGroup T] [Module ℂ T] (ρ : Representation ℂ K T)
    (f : T →ₗ[ℂ] Y.V)
    (hf : ∀ k v, f (ρ k v) = Y.act k (f v))
    (h : ∀ v, S.realize (f v) 1 = 0) :
  f = 0 := by
  apply LinearMap.ext
  intro v
  apply S.separates (f v)
  intro k
  have hv := h (ρ k v)
  rw [hf k v, S.translate, one_mul] at hv
  exact hv

theorem modulus_product {G : Type} [Group G] [TopologicalSpace G]
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    (D : Decomposition Q dk)
    (q p : Q) :
  (Real.sqrt (D.δ (q*p)) : ℂ) = (Real.sqrt (D.δ q) : ℂ) * (Real.sqrt (D.δ p) : ℂ) := by
  rw [map_mul, Real.sqrt_mul (D.positive q).le, Complex.ofReal_mul]

theorem compact_lift_unique {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {D : Decomposition Q dk} {X : Action H} {Y : Action G}
    (S : Sections D X Y)
    {f g : G → X.V} (hf : Covariant S f) (hg : Covariant S g)
    (e : ∀ k : K, f k = g k) :
  f = g := by
  funext a
  have hf' := hf (D.q a) (D.κ a : G)
  have hg' := hg (D.q a) (D.κ a : G)
  rw [D.factor a, e (D.κ a)] at hf'
  rw [D.factor a] at hg'
  exact hf'.trans hg'.symm

end BMSZ.Theory.LeviExtension
