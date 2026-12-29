import CombUnipotent.Howe.FirstDegree
import CombUnipotent.Theory.InductionCartanPull

/-!
# Both contractions of a paired coefficient

The maps in the oscillator variable are continuous for each fixed
functional. The transposition identity is a scalar equation. In
particular there is no choice of topology on a space of functionals.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair
open BMSZ.Howe InducedUnitary

def reverse (P : Pair) : Pair where
  source := P.target
  target := P.source
  W := Langlands.pull (show P.source.G × P.target.G →* P.target.G × P.source.G from
    ⟨⟨Prod.swap,rfl⟩,fun _ _ ↦ rfl⟩) P.W

variable {P : Pair} {X : Action P.source.G} {Y : Action P.target.G}

structure Slices (P : Pair) (X : Action P.source.G) (Y : Action P.target.G) where
  B : (X.V →L[ℂ] ℂ) →ₗ[ℂ] P.W.V →ₗ[ℂ] Y.V
  A : (Y.V →L[ℂ] ℂ) →ₗ[ℂ] P.W.V →ₗ[ℂ] X.V
  contB : ∀ L, Continuous (B L)
  contA : ∀ M, Continuous (A M)
  transpose : ∀ (L : X.V →L[ℂ] ℂ) (M : Y.V →L[ℂ] ℂ) w, M (B L w) = L (A M w)
  covB : ∀ g h (L : X.V →L[ℂ] ℂ) w, B L (P.W.act (g,h) w) = Y.act g (B (L.comp (operators X h)) w)
  covA : ∀ g h (M : Y.V →L[ℂ] ℂ) w, A M (P.W.act (g,h) w) = X.act h (A (M.comp (operators Y g)) w)

namespace Slices
variable (b : P.Slices X Y)

def flip : P.reverse.Slices Y X where
  B := b.A
  A := b.B
  contB := b.contA
  contA := b.contB
  transpose L M w := (b.transpose M L w).symm
  covB g h := b.covA h g
  covA g h := b.covB h g

def Nonzero : Prop := ∃ x w, b.B x w ≠ 0

def Kills (N : Submodule ℂ P.W.V) : Prop := ∀ x, N ≤ LinearMap.ker (b.B x)

theorem flip_nonzero [SeparatingDual ℂ Y.V] (hb : b.Nonzero) : b.flip.Nonzero := by
  obtain ⟨L,w,h⟩ := hb
  by_contra hn
  apply h
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro M
  have he : b.A M w = 0 := Classical.byContradiction fun e ↦ hn ⟨M,w,e⟩
  rw [b.transpose,he,map_zero,map_zero]

theorem target_act (g x w) : b.B x (P.W.act (g,1) w) = Y.act g (b.B x w) := by
  rw [b.covB,map_one]
  rfl

theorem source_act (h x w) :
    b.B x (P.W.act (1,h) w) = b.B (x.comp (operators X h)) w := by
  rw [b.covB,map_one]
  rfl

def subMul (a : P.Slices X Y) (c : ℂ) : P.Slices X Y where
  B := b.B - c • a.B
  A := b.A - c • a.A
  contB L := (b.contB L).sub (continuous_const.smul (a.contB L))
  contA M := (b.contA M).sub (continuous_const.smul (a.contA M))
  transpose L M w := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,b.transpose,a.transpose]
  covB g h L w := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,b.covB,a.covB]
  covA g h M w := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,b.covA,a.covA]

end Slices
end BMSZ.Theory.GoodCoinvariant.Pair
