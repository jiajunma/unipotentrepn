import CombUnipotent.Theory.WavefrontExponentialBlocks

/-! # Determinants on the three associated graded spaces of a parabolic -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
open Module LinearMap
open scoped Classical

variable {U L W : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup L] [Module ℝ L]
    [AddCommGroup W] [Module ℝ W]

/-- The diagonal blocks are the maps on the nilradical, Levi quotient
and opposite quotient. No splitting is assumed to be invariant. -/
structure Graded (f : Module.End ℝ (U × L × W))
    (a : Module.End ℝ U) (b : Module.End ℝ L) (d : Module.End ℝ W) : Prop where
  radical : ∀ u, f (u,0) = (a u,0)
  levi : ∀ y, (f (0,y,0)).2 = (b y,0)
  opposite : ∀ z, (f (0,0,z)).2.2 = d z

variable {f : Module.End ℝ (U × L × W)} {a : Module.End ℝ U}
    {b : Module.End ℝ L} {d : Module.End ℝ W}

theorem Graded.determinant [FiniteDimensional ℝ U] [FiniteDimensional ℝ L] [FiniteDimensional ℝ W]
    (h : Graded f a b d) :
    LinearMap.det f = LinearMap.det a * (LinearMap.det b * LinearMap.det d) := by
  let g := snd ℝ U (L × W) ∘ₗ f ∘ₗ inr ℝ U (L × W)
  rw [det_two f a g h.radical (fun _ ↦ rfl), det_two g b d h.levi h.opposite]

theorem Graded.levi_apply (h : Graded f a b d) (x : U) (y : L) :
    (f (x,y,0)).2 = (b y,0) := by
  rw [show (x,y,(0 : W)) = (x,0) + (0,y,0) by simp, map_add,h.radical,
    Prod.snd_add,h.levi,zero_add]

theorem Graded.last (h : Graded f a b d) (x : U) (y : L) (z : W) :
    (f (x,y,z)).2.2 = d z := by
  rw [show (x,y,z) = (x,y,0) + (0,0,z) by simp,map_add,
    Prod.snd_add,h.levi_apply,Prod.snd_add,h.opposite,zero_add]

end BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
