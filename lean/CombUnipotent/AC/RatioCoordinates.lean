import CombUnipotent.AC.RationalTests

/-! # Pulling polynomial coordinates back through a matrix parametrization -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}

open MvPolynomial

variable {k : ℕ} {A : Type} {R : A → (Fin k → ℂ) → Prop} {f g : A → ℂ}

theorem Ratio.constant (a : ℂ) : Ratio R (fun _ ↦ a) :=
  ⟨C a,1,fun _ _ _ ↦ by simp⟩

theorem Ratio.add (hf : Ratio R f) (hg : Ratio R g) : Ratio R (fun y ↦ f y + g y) := by
  obtain ⟨p,q,hf⟩ := hf
  obtain ⟨r,s,hg⟩ := hg
  refine ⟨p*s + q*r,q*s,fun y z h ↦ ?_⟩
  rw [map_add,map_mul,map_mul,map_mul,(hf y z h).2,(hg y z h).2]
  exact ⟨mul_ne_zero (hf y z h).1 (hg y z h).1,by ring⟩

theorem Ratio.mul (hf : Ratio R f) (hg : Ratio R g) : Ratio R (fun y ↦ f y * g y) := by
  obtain ⟨p,q,hf⟩ := hf
  obtain ⟨r,s,hg⟩ := hg
  refine ⟨p*r,q*s,fun y z h ↦ ?_⟩
  rw [map_mul,map_mul,(hf y z h).2,(hg y z h).2]
  exact ⟨mul_ne_zero (hf y z h).1 (hg y z h).1,by ring⟩

theorem Ratio.polynomial {E : Type} [AddCommGroup E] [Module ℂ E]
    {R : E → (Fin k → ℂ) → Prop} (hl : ∀ l : Dual ℂ E, Ratio R l)
    {u : E → ℂ} (hu : u ∈ Zariski.functions E) : Ratio R u := by
  unfold Zariski.functions at hu
  induction hu using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨l,rfl⟩ := hp
    exact hl l
  | algebraMap a => exact constant a
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact ha.mul hb

end BMSZ.AC.Boundary
