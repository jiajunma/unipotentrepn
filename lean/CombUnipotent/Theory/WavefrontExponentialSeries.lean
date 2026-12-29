import CombUnipotent.Theory.WavefrontExponentialPowers

/-! # Evaluation of a common power series along the parabolic filtration -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
open Module LinearMap
open scoped Classical

variable {U L W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {f : Module.End ℝ (U × L × W)} {a : Module.End ℝ U}
    {b : Module.End ℝ L} {d : Module.End ℝ W}

def Evaluates (c : ℕ → ℝ) (a b : Module.End ℝ U) : Prop :=
  ∀ u, HasSum (fun j ↦ c j • (a^j) u) (b u)

theorem Graded.series {c : ℕ → ℝ}
    {F : Module.End ℝ (U × L × W)} {A : Module.End ℝ U}
    {B : Module.End ℝ L} {D : Module.End ℝ W}
    (h : Graded f a b d)
    (s : Evaluates c f F) (t : Evaluates c a A)
    (v : Evaluates c b B) (w : Evaluates c d D) :
    Graded F A B D where
  radical u := by
    apply (s (u,0)).unique
    simpa only [fun j ↦ (h.pow j).radical u, Prod.smul_mk,smul_zero] using
      (t u).prodMk (hasSum_zero (β := ℕ) (α := L × W))
  levi y := by
    apply ((s (0,y,0)).map (snd ℝ U (L × W)) continuous_snd).unique
    have H (j : ℕ) : (c j • (f ^ j) (0,y,0)).2 = (c j • (b ^ j) y,(0 : W)) := by
      change c j • ((f ^ j) (0,y,0)).2 = _
      rw [(h.pow j).levi y,Prod.smul_mk,smul_zero]
    simpa only [Function.comp_def,snd_apply,H] using
      (v y).prodMk (hasSum_zero (β := ℕ) (α := W))
  opposite z := by
    apply (((s (0,0,z)).map (snd ℝ U (L × W)) continuous_snd).map (snd ℝ L W) continuous_snd).unique
    have H (j : ℕ) : (c j • (f ^ j) (0,0,z)).2.2 = c j • (d ^ j) z := by
      change c j • ((f ^ j) (0,0,z)).2.2 = _
      rw [(h.pow j).opposite z]
    simpa only [Function.comp_def,snd_apply,H] using w z

end BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
