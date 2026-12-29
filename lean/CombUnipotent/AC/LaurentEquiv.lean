import CombUnipotent.AC.LaurentProjection

/-! # Equivariance on the actual Laurent kernel and its reduction -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
open Filtered
variable {F : Levels k U} {J : Levels k V}

theorem lift_intertwine {r : ℤ} (d : Arrow F J) (A : Operator F r) (B : Operator J r)
    (h : ∀ x, d.base (A.op x) = B.op (d.base x)) (u : F.rees) :
    d.lift (A.lift u) = B.lift (d.lift u) :=
  Subtype.ext <| funext fun i ↦ h (u.val (i-r))

theorem lift_commute {m n : ℤ} (A : Operator F m) (B : Operator F n)
    (h : ∀ x, A.op (B.op x) = B.op (A.op x)) (u : F.rees) :
    A.lift (B.lift u) = B.lift (A.lift u) := by
  apply Subtype.ext
  funext i
  change A.op (B.op (u.val (i-m-n))) = B.op (A.op (u.val (i-n-m)))
  rw [h,show i-m-n = i-n-m by omega]

variable (a : G → Operator F 0) (X : I → Operator F 1)

theorem compact_kernel (d : Arrow F J) (hr : d.base.ker = underlying a X)
    (b : G → Operator J 0) (he : ∀ g x, d.base ((a g).op x) = (b g).op (d.base x)) :
    Stable (fun g ↦ (a g).lift) (Rees.saturation F.shift (upstairs a X)) := by
  rw [← quotient_kernel a X d hr]
  intro g u hu
  rw [LinearMap.mem_ker,lift_intertwine d (a g) (b g) (he g),LinearMap.mem_ker.mp hu,map_zero]

theorem compact_symbols (d : Arrow F J) (hi : ∀ n, (F.piece n).map d.base = J.piece n)
    (hr : d.base.ker = underlying a X)
    (b : G → Operator J 0) (he : ∀ g x, d.base ((a g).op x) = (b g).op (d.base x))
    (c : G → End k F.Gr) (hc : ∀ g u, F.symbol ((a g).lift u) = c g (F.symbol u)) :
    Stable c d.gr.ker := by
  rw [quotient_symbol_kernel a X d hi hr]
  rintro g _ ⟨x,hx,rfl⟩
  exact ⟨_,compact_kernel a X d hr b he g x hx,hc g x⟩

end BMSZ.AC.Relative
