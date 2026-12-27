import CombUnipotent.MYD.ThetaCoeffInverse

/-! # Ordinary theta lifts are partial pullbacks in the marked bases -/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
open scoped Classical
variable {γ : RootType} {E F : ILS} {xs ys : DualPart} {s : BMSZ.Analysis.Kind}
  {w : Signs} {k δ : ℕ} {v : MarkedCycle}

/-- A failed inverse contributes zero. A successful inverse reads a single
integer coefficient of the original marked cycle. -/
def readCoeff (v : MarkedCycle) (X : Option ILS) : ℤ :=
  X.elim 0 fun E ↦ v E.marked

theorem readCoeff_generator (hs : sig E.unmark = w) (γ : RootType) (F : ILS) :
    readCoeff (generator E) (inverse? γ w F) =
      if Descends F.unmark E.unmark ∧ Compatible γ w E F then 1 else 0 := by
  split
  · next h =>
    obtain ⟨X,hx,he⟩ := (inverse_iff hs).mpr h
    rw [hx]
    change generator E X.marked = 1
    rw [generator,he,Finsupp.single_eq_same]
  · next hn =>
    cases he : inverse? γ w F with
    | none => rfl
    | some X =>
      exact Finsupp.single_eq_of_ne fun h ↦ hn ((inverse_iff hs).mp ⟨X,he,h.symm⟩)

theorem readCoeff_linear {f : MarkedCycle →ₗ[ℤ] MarkedCycle} {X : Option ILS}
    (h : ∀ E, Typed s E → HasShape E.unmark ys → sig E.unmark = w →
      f (generator E) F.marked = readCoeff (generator E) X)
    (hv : v ∈ Submodule.span ℤ (markedFibre s ys w)) :
    f v F.marked = readCoeff v X := by
  induction hv using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨E,he,hs,hz,rfl⟩ := hm
    exact h E he hs hz
  | zero => rw [map_zero]; cases X <;> rfl
  | add _ _ _ _ hx hy =>
    rw [map_add,add_apply,hx,hy]
    cases X <;> simp [readCoeff]
  | smul a _ _ hx =>
    rw [map_zsmul,smul_apply,hx]
    cases X <;> simp [readCoeff]

/-- The partial inverse computes the marked coefficient on a virtual
source of any allowed even defect in B,D. -/
theorem bd_pullback (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hp : xs.SortedGE) (hf : Typed (ordinary γ) F) (ht : HasShape F.unmark xs)
    (hv : v ∈ Submodule.span ℤ
      (markedFibre (ordinary γ).dual (DualPart.addFirst (2*k) xs.tail) w)) :
    let z := sig F.unmark
    bdCorrected γ z.1 z.2 k v F.marked = readCoeff v (inverse? γ w F) := by
  intro z
  refine readCoeff_linear ?_ hv
  intro E he hs hz
  rw [bd_coeff ho hp he hf hs ht,readCoeff_generator hz]
  have hn : ¬(γ = .C ∨ γ = .M) := by rcases ho with rfl|rfl|rfl <;> decide
  simp only [Compatible,ite_eq_right hn]

/-- The formula for C and M uses the genuine character attached to w.
There is no bound of one on the defect. -/
theorem cm_pullback (hm : γ = .C ∨ γ = .M)
    (hp : xs.SortedGE) (hf : Typed (ordinary γ) F) (ht : HasShape F.unmark xs)
    (hv : v ∈ Submodule.span ℤ
      (markedFibre (ordinary γ).dual (DualPart.addFirst δ xs.tail) w)) :
    cm γ (γ.cmExponent (intPair w)) δ (diagonal xs) v F.marked =
      readCoeff v (inverse? γ w F) := by
  refine readCoeff_linear ?_ hv
  intro E _ hs hz
  rw [cm_coeff hm hp hf hs ht,readCoeff_generator hz]
  simp only [Compatible,ite_eq_left hm]

/-- In particular the row of the matrix is zero or a coordinate projection. -/
theorem readCoeff_range (v : MarkedCycle) (X : Option ILS) :
    readCoeff v X = 0 ∨ ∃ E : ILS, X = some E ∧ readCoeff v X = v E.marked := by
  cases X with
  | none => exact Or.inl rfl
  | some E => exact Or.inr ⟨E,rfl,rfl⟩

end BMSZ.Orbit.MYD.Theta
