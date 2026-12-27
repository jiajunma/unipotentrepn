import CombUnipotent.CrossAction.CanonicalSimple

/-! # Good descents, real type II eigenvectors and the two scalar cases -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table
namespace Simple

variable {A I : Type} [Fintype A]
    {s : I} {H : I → A → A → Ring} {U : Set A} {i x y : A}

theorem move_column (s : I) (h : x ∈ U) : Reached H U (H s x) := by
  rw [← act_on_seed (H s) x]
  exact .move s (.start x h)

theorem complex_descent (a : H s x = column x (.up i)) (h : x ∈ U) :
    Reached H U (seed i) := by
  have p := move_column (H := H) s h
  rw [a,column] at p
  simpa using p.sub ((Reached.start x h).scale w)

theorem realI_descent (a : H s x = column x (.imagI y i))
    (h : x ∈ U) (k : y ∈ U) : Reached H U (seed i) := by
  have p := move_column (H := H) s h
  rw [a,column] at p
  simpa using p.sub (((Reached.start x h).add (.start y k)).scale w)

theorem realII_sum (a : H s x = column x (.imagII i y))
    (h : x ∈ U) : Reached H U (seed i + seed y) := by
  have p := move_column (H := H) s h
  rw [a,column] at p
  simpa using p.sub ((Reached.start x h).scale (w+w))

/-- The two upper labels may be inseparable by generation. Their sum
is enough to derive a scalar equation for the missing column. -/
theorem realII_descent (a : H s x = column x (.imagII i y))
    (z : H s i = column i (.realII y x))
    (h : x ∈ U) : Reached H U (H s i - eigenvalue • seed i) := by
  have eq : H s i - eigenvalue • seed i =
      (1-w^2) • seed x - w • (seed i + seed y) := by
    rw [z,column,eigenvalue,add_smul,smul_add]
    abel
  rw [eq]
  exact ((Reached.start x h).scale _).sub ((realII_sum a h).scale _)

theorem compact_descent (a : H s i = column i .compact) :
    Reached H U (H s i - eigenvalue • seed i) := by
  rw [a,column,sub_self]
  exact .zero

theorem nonparity_ascent (a : H s i = column i .nonparity) :
    Reached H U (H s i - (0 : Ring) • seed i) := by
  rw [a,column,zero_smul,sub_self]
  exact .zero

end Simple

end Canonical

end BMSZ.Counting.CrossAction
