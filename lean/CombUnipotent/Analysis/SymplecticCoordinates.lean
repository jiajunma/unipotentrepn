import CombUnipotent.Analysis.SymplecticEstimate
import CombUnipotent.Analysis.DefiningCartanInvariance

/-!
# Signed Cartan coordinates and covering groups in the classical estimates
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory ClassicalSpace Heisenberg RootDensity

variable {l : ℕ}
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {hd : C.IsHoweDual D}
  {G H K : Type*} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [CompactSpace K]
  {S T : Signature} {t : G → Analysis.Coord S.rank} {r : H → Analysis.Coord T.rank}

structure Coordinates (C : ClassicalSpace V) (S : Signature)
    (t : G → Analysis.Coord S.rank) where
  rep : G →* C.realGroup
  factor : ∀ g, Nonempty (Factor (rep g) S.copies S.zeroWeights (t g))
  identity : t 1 = 0

namespace Coordinates

def project (M : C.MatrixModel G) (S : Signature) (hf : S.Fits C) (π : H →* G)
    (u : H → Analysis.Coord S.rank)
    (e : ∀ x, (fun i ↦ |u x i|) = M.coord S hf (π x)) : Coordinates C S u where
  rep := M.rep.toMonoidHom.comp π
  factor x := signed_factor M S hf (π x) _ (e x)
  identity := by
    have h := e 1
    rw [map_one,(M.coord_zero S hf 1).mpr M.compact.one_mem] at h
    ext i
    exact abs_eq_zero.mp (congrFun h i)

def ofMatrix (M : C.MatrixModel G) (S : Signature) (hf : S.Fits C) :
    Coordinates C S (M.coord S hf) where
  rep := M.rep.toMonoidHom
  factor := canonical M S hf
  identity := (M.coord_zero S hf 1).mpr M.compact.one_mem

end Coordinates

theorem dual_copies (e : T.kind = S.kind.dual) : S.copies = T.copies := by
  have h : (S.copies : ℝ) = (T.copies : ℝ) := by
    rw [S.copies_eq,T.copies_eq,e,Kind.dual_mult]
  exact_mod_cast h

theorem weights_dim (S : Signature) : 2*S.copies*S.rank + S.zeroWeights = S.dim :=
  Nat.add_sub_of_le S.weight_bound

variable {F : Adapted (C.howeSpace D hd) l} (P : Cover F K)
  (X : Coordinates C S t) (Y : Coordinates D T r) (A : Oscillator (G × H) l)

def cartanFrames (e : T.kind = S.kind.dual) (hA : Implements F X.rep Y.rep A) (P : Cover F K) :
    Oscillator.CartanFrames K A S.copies S.zeroWeights T.zeroWeights
      (t ∘ Prod.fst) (r ∘ Prod.snd) :=
  frames (P.rotations rfl) F X.rep Y.rep A hA _ _ X.factor
    (fun y ↦ by rw [dual_copies e]; exact Y.factor y)

def chart (e : T.kind = S.kind.dual) (hA : Implements F X.rep Y.rep A) (P : Cover F K) :
    OscillatorChart K l A.coeff S.kind.mult S.dim T.dim (t ∘ Prod.fst) (r ∘ Prod.snd) := by
  have h := (cartanFrames X Y A e hA P).chart
  rw [weights_dim S,dual_copies e,weights_dim T,T.copies_eq,e,Kind.dual_mult] at h
  exact h

end BMSZ.Analysis.Symplectic
