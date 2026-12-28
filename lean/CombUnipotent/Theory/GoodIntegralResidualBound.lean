import CombUnipotent.Theory.GoodIntegralResidualDescent

/-! # The full support estimate in Lemma 7.9(d) -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot FullBound

open ClassicalGroup StarExact StarExact.IntegralTests CompletedTensor Symplectic.Two
open Heisenberg.TensorIdentification
attribute [local instance] StarExact.full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {L : Sections R} {Y : Sections U}

variable {I : Type} [Fintype I] (Z : F.Residue I)
variable {f : (∀ k, F.space k) →L[ℂ] L.X}
    {p : L.X →L[ℂ] (∀ i, Z.space i)}

variable {a : A.CoverData} {v : MarkedCycle}
    {T W : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace W] {B : Pairing X T} {D : Pairing L.X W} {u : U.CoverData}

set_option maxHeartbeats 750000 in
theorem residual_bound (h : Setup s xs q) (hc : s = .Cstar) (k : Cases s xs)
    (hv : (assignment a (DualPart.momentDescent xs (q.1+q.2))).has π v)
    {z : SYD.Cycle}
    (hfull : (Weak.actual u (doubledOrbit s xs (q.1+q.2))).has (piAct (terminal F π)) z)
    (hf : ∀ g x, f (piAct F.action g x) = L.τ g (f x))
    (hp : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    (C : Y.Dual) (hP : Presents A.dg (coefficients π B) D (L.τ ∘ F.j) (L.τ ∘ F.ι) Y.τ)
    {G : Layers U.V Y.X}
    (g : Layers.Good (U.native.paths u.finite) U.native.K.subtype Y.τ G)
    (hY : ∀ y, Continuous fun w ↦ Y.τ w y) :
    Controlled u (doubledOrbit s xs (q.1+q.2)) Y.τ := by
  have := A.right
  obtain ⟨P,⟨J⟩,hU⟩ := hP
  have hπ (g b x y) : coefficients π B g (π b x) y = coefficients π B (g*b) x y := by
    simp only [Symplectic.coefficients,map_mul]
    rfl
  have ha (g b z) : L.τ (F.j g) (L.τ (F.j b) z) = L.τ (F.j (g*b)) z := by
    rw [map_mul,map_mul]
    rfl
  have hA := J.invariant π hπ ha
  obtain ⟨j,hj,hj'⟩ := incoming F h P (π := π)
    (fun g x z ↦ by
      have eq := hA g (pureTensor x z)
      rwa [StarExact.diagonal,CompletedTensor.map_pure] at eq)
    (fun k x z ↦ by
      have eq := hU k (pureTensor x z)
      rwa [CompletedTensor.map_pure] at eq) f hf
  have h₀ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < 0 := by
    have : (0 : ℝ) ≤ kappa s xs.sum (q.1+q.2) := Nat.cast_nonneg _
    linarith
  obtain ⟨b,hb,he'⟩ := Residual.descend (F := F) (π := π) (L := L) (Y := Y)
    (I := I) (P := ∀ i, F.space i) (Q := total F π)
    (H := fun i ↦ (Z.H i).G) (l := Z.l) (m := Z.m) (n := Z.n)
    (B := fun i ↦ (Z.d i).first) (C := fun i ↦ (Z.d i).second)
    (O := fun i ↦ (Z.d i).ambient) (t := piAct (terminal F π)) (p := p) (f := f)
    (Z.splits h (Submodule.zero_mem _) h₀ hc k)
    hp ho hk he P J.onto J.opened hA hU j hj hj'
  have hC : IsClosed ((inclusion j).range : Set Y.X) := inclusion_closed j
  have : T2Space (Cokernel (inclusion j)) := inferInstanceAs (T2Space (Y.X ⧸ (inclusion j).range))
  have : SeparatingDual ℂ (Cokernel (inclusion j)) :=
    separating_quotient (S := (inclusion j).range) hC
  have hz := lower_quotient Z h hc k hv u (V := Cokernel (inclusion j)) (r := outgoing j hj) b hb he'
  exact closed_term (Z := Cokernel (inclusion j)) (X := total F π) (t := piAct (terminal F π))
    (Y := Y) (r := outgoing j hj) hfull g (Weak.compact_admits (A := U) hY) C hz j hj
    (inclusion j).range.mkQL (inclusion j).range.mkQ_surjective (fun _ _ ↦ rfl) (exact_at j)

end BMSZ.Theory.GoodIntegral.Residual
