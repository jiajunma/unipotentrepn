import CombUnipotent.Theory.JAMSCharacter

/-! # Induction from the actual Lie generators and commutators in the enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem gen_lie {f : Family} {n : ℕ} (x y : f.Lie n) :
    ι ℂ ⁅x, y⁆ = ι ℂ x * ι ℂ y - ι ℂ y * ι ℂ x := by
  exact LieHom.map_lie (ι ℂ) x y

theorem commutator_leibniz {f : Family} {n : ℕ} (x : f.Lie n) (u v : f.U n) :
    ι ℂ x * (u * v) - (u * v) * ι ℂ x = (ι ℂ x * u - u * ι ℂ x) * v + u * (ι ℂ x * v - v * ι ℂ
      x) := by noncomm_ring

theorem adjoint_refl {f : Family} {n : ℕ} :
    Adjoint (AlgEquiv.refl : f.U n ≃ₐ[ℂ] f.U n) := by
  refine ⟨1, ?_, ?_⟩
  · simp
  · intro x
    exact ⟨x, by simp, rfl⟩

theorem adjoint_comp {f : Family} {n : ℕ} {a b : f.U n ≃ₐ[ℂ] f.U n} (ha : Adjoint a) (hb : Adjoint
    b) :
    Adjoint (a.trans b) := by
  obtain ⟨g, hg, ha'⟩ := ha
  obtain ⟨h, hh, hb'⟩ := hb
  refine ⟨h * g, ?_, ?_⟩
  · simp only [Units.val_mul, Matrix.transpose_mul]
    calc
      g.valᵀ * h.valᵀ * f.gram n * (h.val * g.val) =
          g.valᵀ * (h.valᵀ * f.gram n * h.val) * g.val := by
            simp only [mul_assoc]
      _ = g.valᵀ * f.gram n * g.val := by rw [hh]
      _ = f.gram n := hg
  · intro x
    obtain ⟨y, hy, hay⟩ := ha' x
    obtain ⟨z, hz, hbz⟩ := hb' y
    refine ⟨z, ?_, ?_⟩
    · simp only [Units.val_mul]
      calc
        z.val * (h.val * g.val) = (z.val * h.val) * g.val :=
          (mul_assoc z.val h.val g.val).symm
        _ = (h.val * y.val) * g.val := by rw [hz]
        _ = h.val * (y.val * g.val) := mul_assoc h.val y.val g.val
        _ = h.val * (g.val * x.val) := by rw [hy]
        _ = (h.val * g.val) * x.val :=
          (mul_assoc h.val g.val x.val).symm
    · change b (a (UniversalEnvelopingAlgebra.ι ℂ x)) =
        UniversalEnvelopingAlgebra.ι ℂ z
      rw [hay]
      exact hbz

theorem enveloping_induction {f : Family} {n : ℕ} (P : f.U n → Prop) (hs : ∀ c : ℂ, P (algebraMap ℂ
    (f.U n) c)) (hg : ∀ x : f.Lie n, P (ι ℂ x)) (ha : ∀ a b, P a → P b → P (a + b)) (hm : ∀ a b, P
    a → P b → P (a * b)) (a : f.U n) :
    P a := by
  let π := UniversalEnvelopingAlgebra.mkAlgHom ℂ (f.Lie n)
  have hπ : Function.Surjective π :=
    RingCon.mkₐ_surjective (α := ℂ) (UniversalEnvelopingAlgebra.ringCon ℂ (f.Lie n))
  obtain ⟨b, rfl⟩ := hπ a
  refine TensorAlgebra.induction (C := fun y ↦ P (π y)) ?_ ?_ ?_ ?_ b
  · intro c
    rw [π.commutes]
    exact hs c
  · intro x
    exact hg x
  · intro u v hu hv
    rw [map_mul]
    exact hm (π u) (π v) hu hv
  · intro u v hu hv
    rw [map_add]
    exact ha (π u) (π v) hu hv

theorem gen_algebra_commute {f : Family} {n : ℕ} (x : f.Lie n) (c : ℂ) :
    ι ℂ x * algebraMap ℂ (f.U n) c - algebraMap ℂ (f.U n) c * ι ℂ x = 0 := by
  exact sub_eq_zero.mpr (Algebra.commutes c (ι ℂ x)).symm

end BMSZ.Theory.Paper.JAMS.Family
