import CombUnipotent.Analysis.OpenCellCompactTenFixed

/-! # Applying the principal-series comparison to open-orbit realizations -/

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


/-- Direct-sum form of Lemma 7.9(a)--(c). The intertwiner is given
on the original sections, independently of all pairings. -/
theorem principal_direct
    {I : Type} [Fintype I] {L : I → Sections R} {Y : I → Sections U}
    (hc : (Fintype.card I : ℤ) = doubleFactor s)
    (hp : ∀ r, F.SectionInduction π J v (L r) (Y r))
    (e : (∀ k, F.space k) ≃L[ℂ] (∀ r, (L r).X))
    (he : ∀ g z, e (piAct F.action g z) = piAct (fun r a ↦ (L r).τ a) g (e z)) :
    F.PrincipalData π J v := by
  choose b c h using hp
  exact .direct (L := fun r ↦ (L r).principal (b r)) (Y := fun r ↦ (Y r).principal (c r))
    hc h e he

attribute [local instance] StarExact.full_smul

/-- Residual form of Lemma 7.9(d), using the same open-orbit conclusion. -/
theorem principal_residual
    {I : Type} [Fintype I] (Z : F.Residue I)
    {L : Sections R} {Y : Sections U}
    {f : (∀ k, F.space k) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ r, Z.space r)}
    {O : Type} [Fintype O] {P : Paths U.V U.G O}
    (hC : s = .Cstar)
    (hp : F.SectionInduction π J v L Y)
    (hi : Function.Injective f) (hf : ∀ g u, f (piAct F.action g u) = L.τ g (f u))
    (hsurj : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (he : ∀ g w, p (L.τ g w) = Z.action g (p w))
    (hg : ∀ (M : Submodule ℂ Y.X), IsClosed (M : Set Y.X) →
      ∀ h : ∀ g y, y ∈ M → Y.τ g y ∈ M, SchwartzGenerated U.dg
        (RadialGrowth.weight U.native.coord) U.native.K.subtype (restricted Y.τ M h))
    (hw : F.W.Visible P U.native.K.subtype (doubledOrbit s xs (q.1+q.2)))
    (hl : ∀ r, Smaller.{_,_,_,_,_,0,0,0,0} P U.native.K.subtype xs.sum (Z.lifts π r)) :
    F.PrincipalData π J v := by
  obtain ⟨b,c,h⟩ := hp
  exact .residual (L := L.principal b) (Y := Y.principal c) (f := f) (p := p)
    Z hC h hi hf hsurj ho hk he hg hw hl

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
