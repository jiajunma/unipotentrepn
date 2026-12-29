import CombUnipotent.AC.Positive
import CombUnipotent.AC.Relations

/-! # The unique positive map on the full stabilizer groups -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points}
  {j : (orbitRanks P xs).points}

variable (hs : ClassicalCover s) (ht : ClassicalCover t) (c : Polarized P Q xs α β)

variable {L L' : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
    KGroup (dualCover t) xs}

include hs ht c

theorem on_bundle (h : OnGenerators L)
    (A : Generator s (DualPart.momentDescent xs (finrank ℂ V))) :
    L ((Stabilizer.full s (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V)))).bundle A) =
      total hs ht c A := by
  obtain ⟨v,hv,he⟩ := h A
  refine he.trans (Finset.sum_congr rfl (fun j _ ↦ ?_))
  exact (summand hs ht c A j).unique (hv j) (piece_is_summand hs ht c A j)

theorem unique (h : OnGenerators L) (h' : OnGenerators L') : L = L' := by
  have he : L.toIntLinearMap = L'.toIntLinearMap :=
    Homogeneous.class_ext
      (P := Stabilizer.full s (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V)))) fun i ↦
      (on_bundle hs ht c h i).trans (on_bundle hs ht c h' i).symm
  exact congrArg LinearMap.toAddMonoidHom he

theorem positive_map (m : PolynomialActions s t β a b) :
    ∃! L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs,
      Monotone L ∧ OnGenerators L := by
  obtain ⟨L,hl,he⟩ := positive
    (B := Stabilizer.full s (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))))
    (C := Stabilizer.full (dualCover t) (orbitRanks P xs)) (total hs ht c)
    (fun A ↦ Finset.sum_nonneg fun j _ ↦ piece_nonneg hs ht c A j)
    (fun A B C ↦ total_add hs ht c A B C m)
  have hv : OnGenerators L :=
    fun A ↦ ⟨_,piece_is_summand hs ht c A,he A⟩
  exact ⟨L,⟨hl,hv⟩,fun _ h ↦ unique hs ht c h.2 hv⟩

end BMSZ.AC.Joint
