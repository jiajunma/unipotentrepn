import CombUnipotent.Analysis.OpenCellCompactTenRestrictions

/-! # Filtered residual comparison on the induced sections -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V]
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Family

variable (F : Family A U R s xs q)


attribute [local instance] StarExact.full_smul

/-- Filtered residual form of Lemma 7.9(d), using the same open-orbit conclusion. -/
theorem principal_filtered
    {I : Type} [Fintype I] (Z : F.Residue I)
    {L : Sections R} {Y : Sections U}
    {f : (∀ k, F.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    {O : Type} [Fintype O] {P : Paths U.V U.G O}
    (hC : s = .Cstar)
    (hp : F.SectionInduction π J v L Y)
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct F.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    {Q₀ : OrbitRanks U.V (doubledOrbit s xs (q.1+q.2))}
    (hA : F.W.Filtered P U.native.K.subtype Q₀)
    (hl : ∀ r, Smaller.{_,_,_,_,_,0,0,0,0} P U.native.K.subtype xs.sum (Z.lifts π r)) :
    F.PrincipalData π J v := by
  obtain ⟨b,c,h⟩ := hp
  exact .filtered (L := L.principal b) (Y := Y.principal c) (f := f) (p := p)
    Z hC h hi hf hsurj ho hk he hA hl

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
