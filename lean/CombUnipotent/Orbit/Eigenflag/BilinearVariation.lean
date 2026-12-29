import CombUnipotent.Orbit.Eigenflag.Variation

/-! # Products of regular germs on dual points -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {σ : Type*} {E V W U : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f g : E → ℂ} {t u : TrivSqZeroExt ℂ ℂ}

variable {F : E → V} {G : E → W} {x : V} {y : W}

variable {H : E → V} {z : V}

theorem variation.smul {s : ℂ} (h : variation e a f s)
    (k : variation e a F x) :
    variation e a (fun b ↦ f b • F b) (s • F 0 + f 0 • x) := by
  intro l
  have h₁ := h LinearMap.id
  have ht := (h₁.mul (k l))
  simp only [LinearMap.id_apply] at ht
  simp only [map_add,map_smul,smul_eq_mul]
  refine Eq.mpr (congrArg (rational_value e a _) ?_) ht
  apply TrivSqZeroExt.ext
  · rfl
  · change s * l (F 0) + f 0 * l x = f 0 * l x + s * l (F 0)
    exact add_comm _ _

theorem variation.sum {ι : Type*} [Fintype ι] {L : ι → E → V} {d : ι → V}
    (h : ∀ i, variation e a (L i) (d i)) :
    variation e a (fun b ↦ ∑ i, L i b) (∑ i, d i) := by
  intro l
  have hs := rational_value.sum (fun i ↦ h i l)
  simp only [map_sum]
  refine Eq.mpr (congrArg (rational_value e a _) ?_) hs
  apply TrivSqZeroExt.ext
  · exact (TrivSqZeroExt.fst_sum Finset.univ
      (fun i ↦ ((l (L i 0),l (d i)) : TrivSqZeroExt ℂ ℂ))).symm
  · exact (TrivSqZeroExt.snd_sum Finset.univ
      (fun i ↦ ((l (L i 0),l (d i)) : TrivSqZeroExt ℂ ℂ))).symm

/-- Product rule with both the ordinary value and its
first variation computed by the same regular germ. -/
theorem variation.bilinear [FiniteDimensional ℂ V]
    (h : variation e a F x) (k : variation e a G y) (B : V →ₗ[ℂ] W →ₗ[ℂ] U) :
    variation e a (fun b ↦ B (F b) (G b)) (B x (G 0) + B (F 0) y) := by
  let d := Module.finBasis ℂ V
  have he (v : V) (w : W) : (∑ i, d.coord i v • B (d i) w) = B v w := by
    have hu := congrArg (fun z ↦ B z w) (d.sum_repr v)
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Basis.coord_apply] using hu
  have hs := variation.sum fun i ↦ (h.map (d.coord i)).smul (k.map (B (d i)))
  simpa only [Finset.sum_add_distrib,he] using hs

theorem variation.apply [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {M : E → V →ₗ[ℂ] W} {N : V →ₗ[ℂ] W}
    (h : variation e a M N) (k : variation e a F x) :
    variation e a (fun b ↦ M b (F b)) (N (F 0) + M 0 x) :=
  h.bilinear k LinearMap.id

theorem variation.mul [FiniteDimensional ℂ V]
    {M L : E → Module.End ℂ V} {N K : Module.End ℂ V}
    (h : variation e a M N) (k : variation e a L K) :
    variation e a (fun b ↦ M b * L b) (N * L 0 + M 0 * K) :=
  h.bilinear k (LinearMap.mul ℂ _)

end BMSZ.Orbit.Eigenflag
