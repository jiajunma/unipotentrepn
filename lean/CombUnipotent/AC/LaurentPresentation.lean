import CombUnipotent.AC.LaurentBracket
import CombUnipotent.AC.LaurentCovariance

/-! # Constructing a presentation on Laurent representatives -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
open Filtered
variable {F : Levels k U} {J : Levels k V}

variable (a : G → Operator F 0) (X : I → Operator F 1)

theorem of_filtered [Fintype I] (p : F.rees →ₗ[k] V) (b : G → End k V)
    (D : I → End k V) (hp : Function.Surjective p) (he : p.ker = F.shift.range)
    (hb : ∀ g u, p ((a g).lift u) = b g (p u))
    (hd : ∀ i u, p ((X i).lift u) = D i (p u))
    (h₀ : Strict fun g ↦ (a g).op)
    (h₁ : Strict fun g ↦ (a g).lift) (h₂ : Strict b)
    (hc : ∀ g i, ∃ c : I → k, ∀ x, (a g).op ((X i).op x) =
      ∑ j, c j • (X j).op ((a g).op x))
    (hk : ∀ i j x, (X i).op ((X j).op x) - (X j).op ((X i).op x) ∈ delta fun g ↦ (a g).op) :
    Presentation (fun g ↦ (a g).lift) b F.shift p (fun i ↦ (X i).lift) D :=
  ⟨F.shift_injective,hp,he,fun g u ↦ ((a g).lift_shift u).symm,hb,
    fun i u ↦ ((X i).lift_shift u).symm,hd,h₁,h₂,lift_cov a X hc,lift_bracket a X h₀ hk⟩

theorem lift_filtered {r : ℤ} (p : F.rees →ₗ[k] V) (A : Operator F r) (P : End k V)
    (ha : ∀ g x, A.op ((a g).op x) = (a g).op (A.op x))
    (hc : ∀ i x, A.op ((X i).op x) = (X i).op (A.op x))
    (hp : ∀ u, p (A.lift u) = P (p u)) :
    Lift (fun g ↦ (a g).lift) F.shift p (fun i ↦ (X i).lift) A.lift P :=
  ⟨fun g ↦ lift_commute _ _ (ha g),A.lift_shift,hp,fun i ↦ lift_commute _ _ (hc i)⟩

end BMSZ.AC.Relative
