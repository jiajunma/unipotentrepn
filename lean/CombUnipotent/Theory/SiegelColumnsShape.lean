import CombUnipotent.Theory.SiegelColumnsCoordinates

/-! # Exact comparison with the translated minor description -/

noncomputable section

namespace BMSZ.Theory.SiegelColumns
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator
open SiegelRegular
open SiegelProper

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable {S : ScalarSection u ψ L} {m n : ℕ} {Q : Form (Fin m) b}
  {A₀ : Operators C b}


variable (E : SiegelWitt.Basis u Q)

variable (S : ScalarSection u ψ L) {W : Submodule ℂ L.X}

variable {E S} (D : Domain E S C n)
include D

variable (a : E.Actions S)
  (hr : Fintype.card (Fin m) = if b then 2*n else 2*n+1)
  (d : (E.chart a hr).Derivatives) (h : (E.chart a hr).Branch C)

theorem shape (l : Classification Q n) (x : Dominant n)
    (hv : V ≤ C.primary) (hs : portion E S V = SiegelRegular.orbit (space Q x)) :
    ((E.chart a hr).columns d h).shape x.val V := by
  intro N hb
  let G := E.chart a hr
  have hu := (ListOf.occurs l x).stable
  rw [← values D hv,hs]
  apply le_antisymm
  · rw [span Q x hb,SiegelRegular.orbit_span,Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨⟨Y,r⟩,rfl⟩,rfl⟩
    obtain ⟨k,hk,he⟩ := D.sheet.pair E 1 Y
    let t := SiegelTranslate.translation E a hr d h k hk
    refine ⟨⟨t,r⟩,?_⟩
    have hc := coordinate D G rfl k hk 1 Y he x.val N r
    have hl : SiegelRegular.left (1 : H Q) = LinearMap.id := by
      ext f Z
      rw [left_apply,one_mul]
      rfl
    rw [hl,LinearMap.id_apply] at hc
    exact hc
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t,r⟩,rfl⟩
  obtain ⟨X,Y,he⟩ := D.sheet.factors E t.k t.kernel
  have hm : coefficient Q x.val N r ∈ space Q x := by
    rw [span Q x hb]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hw := hu.1 X _ (hu.2 Y _ (SiegelRegular.within _ hm))
  exact ⟨_,hw,(coordinate D G rfl t.k t.kernel X Y he x.val N r).symm⟩

theorem spectrum (l : Classification Q n) :
    SiegelOne.Spectrum ((E.chart a hr).columns d h) where
  classify V hv ht := by
    obtain ⟨x,hx⟩ := classify D l hv ht
    exact ⟨x.val,x.prop,shape D a hr d h l x hv hx⟩
  occurs x hx := by
    obtain ⟨V,hv,ht,he⟩ := realize D l ⟨x,hx⟩
    exact ⟨V,hv,ht,shape D a hr d h l ⟨x,hx⟩ hv he⟩

end BMSZ.Theory.SiegelColumns
