import CombUnipotent.AC.SymbolCokernel

/-! # Filtration offsets for the three terms of the relative complex -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

/-- Exterior degree j adds j to the level of every tensor. -/
def Levels.delay (F : Levels k X) (j : ℤ) : Levels k X where
  piece n := F.piece (n-j)
  mono _ _ h := F.mono (sub_le_sub_right h _)
  exhaust x := by
    obtain ⟨i,hi⟩ := F.exhaust x
    exact ⟨i+j,by rw [add_sub_cancel_right]; exact hi⟩

/-- Differential before adding the exterior degrees. -/
structure Raising (F : Levels k X) (G : Levels k Y) where
  op : X →ₗ[k] Y
  raises : ∀ n x, x ∈ F.piece n → op x ∈ G.piece (n+1)

namespace Raising

variable (u : Raising J F) (v : Raising F G)

/-- With the offsets the differential preserves the filtration. -/
def delayed (j : ℤ) : Arrow (F.delay (j+1)) (G.delay j) where
  base := v.op
  maps n x hx := by
    have h := v.raises (n-(j+1)) x hx
    rw [show n-(j+1)+1 = n-j by omega] at h
    exact h

theorem delayed_chain (h : ∀ x, v.op (u.op x) = 0) (x : (J.delay 2).Gr) :
    (v.delayed 0).gr ((u.delayed 1).gr x) = 0 :=
  Arrow.chain_gr (u.delayed 1) (v.delayed 0) h x

/-- Terms preserving the original level disappear in the shifted symbol.
This includes the compact part of the relative differential. -/
theorem delayed_eq (w : Raising F G) (j : ℤ)
    (h : ∀ n x, x ∈ F.piece n → v.op x - w.op x ∈ G.piece n) :
    (v.delayed j).gr = (w.delayed j).gr := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (F.delay (j+1)).symbol_onto z
  rw [Arrow.gr_symbol,Arrow.gr_symbol,← sub_eq_zero,← map_sub,Levels.symbol_eq_zero]
  let y : ℤ → Y := fun n ↦ v.op (x.val (n+1)) - w.op (x.val (n+1))
  have hy : y ∈ (G.delay j).rees := by
    refine ⟨fun n ↦ ?_,(x.prop.2.image (fun i ↦ i-1)).subset ?_⟩
    · have hx : x.val (n+1) ∈ F.piece (n+1-(j+1)) := x.prop.1 _
      rw [show n+1-(j+1) = n-j by omega] at hx
      exact h (n-j) _ hx
    intro n hn
    refine ⟨n+1,fun hm ↦ hn ?_,add_sub_cancel_right _ _⟩
    dsimp [y]
    rw [hm,map_zero,map_zero,sub_self]
  refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
  funext n
  change y (n-1) = v.op (x.val n) - w.op (x.val n)
  simp only [y,sub_add_cancel]

end Raising

/-- Both Fock parities have the same shift when the differential
raises polynomial degree by two or source level by one. -/
theorem fock_offsets (l m j : ℕ) :
    (l+2)/2+m+j = l/2+m+(j+1) ∧ l/2+(m+1)+j = l/2+m+(j+1) ∧
    l/2+m+j < l/2+m+(j+1) := by omega

end BMSZ.AC.Filtered
