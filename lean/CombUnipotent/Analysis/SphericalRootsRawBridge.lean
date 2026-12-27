import CombUnipotent.Analysis.SphericalRootsRaw

/-! # Compatibility of the rank-one products before and after global factorization -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Raw
open RootDensity MeasureTheory Bruhat

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K M L : Subgroup G} {C : Triangular.Chart B (w o)}

def append {d m k : ℕ} (f : Coord d → G) (q : Shell.Space m k → G)
    (x : Coord (d+(m+k))) :=
  let y := Word.partition d m k x
  q y.2 * f y.1

def resize {d e : ℕ} (h : d = e) : Coord d → Coord e := cast (congrArg Coord h)

omit [TopologicalSpace G] in
theorem append_eq {d e m k : ℕ} (f : Coord d → G) (g : Coord e → G)
    (q : Shell.Space m k → G) (h : d = e) (he : ∀ x, f x = g (resize h x))
    (x : Coord (d+(m+k))) :
    append f q x = append g q (resize (congrArg (· + (m+k)) h) x) := by
  subst e
  simp only [append,he,resize,cast_eq]

theorem permute_eq {d e : ℕ} (h : d = e) (p : Fin e ≃ Fin n) (x : Coord d) :
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) ((finCongr h).trans p) x =
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) p (resize h x) := by
  subst e
  rfl

variable [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [LocallyCompactSpace B] (D : ANCoordinates B K)

theorem dim_eq (ps : List (Letter C K)) : Word.dim (letters D ps) = dim ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (· + (p.factor.root.m + p.factor.root.n)) ih

theorem eval_eq (ps : List (Letter C K)) (x : Coord (Word.dim (letters D ps))) :
    Word.eval (letters D ps) x = eval ps (resize (dim_eq D ps) x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact append_eq (Word.eval (letters D ps)) (eval ps)
      (fun y ↦ (p.factor.w : G) * p.factor.u y) (dim_eq D ps) ih x

def _root_.BMSZ.Analysis.Positive.ClassicalRoots.RawWord.expression
    {O : Opposite C K M L} (W : RawWord O) : Expression D O where
  factors := W.factors
  perm := (finCongr (dim_eq D W.factors)).trans W.perm
  relation x := by rw [eval_eq,W.relation,permute_eq]

end BMSZ.Analysis.Positive.ClassicalRoots.Raw
