import CombUnipotent.Howe.FiniteKernel
import CombUnipotent.Analysis.IntegralCycleReflectionCharacters

/-!
# Markings before a change of compact normalization

The reading uses only the action on the graded polynomial module.
A new lift may change the vacuum but must retain the same matrix.
On a class below a multiplicity-free prediction, read the surviving
marking before changing to the normalization of the next row.
-/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.MYD ClassicalSpace ClassicalSpace.PolarOrbit _root_.ILS
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized Cayley.KS
open Cycle Cycle.Stabilizer BMSZ.Howe.SmoothTower
open scoped Classical Fibres

variable {S : ClassicalGroup} {xs : DualPart} {w : MarkedCycle}
  {K L : Type} {M : Type} [AddCommGroup M] [Module (Poly S.V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly S.V) M]
  {s t : Cover (ClassicalLift.Points S) S.space}
  {ρ : K → ClassicalLift.Points S} {τ : L → ClassicalLift.Points S}
  {v : K → M →+ M} {z : ClassicalLift.Points S → M →+ M}

def GradedMark (hρ : Covers s ρ) (xs : DualPart) (v : K → M →+ M) (w : MarkedCycle) : Prop :=
  MultiplicityFree w ∧ Cycle.Valid s ρ xs v ∧
    ((Stabilizer.associated ((orbitRanks_placed S.space xs).index s) hρ).value v,w) ∈
      paired s (orbitRanks S.space xs) S.sig.kind (SquareRoot.root S.space S.sig.kind)

theorem row_normal (S : ClassicalGroup) :
    Normal (rowCover S) (SquareRoot.root S.space S.sig.kind) := by
  rw [row_cover]
  exact FamilyBounds.shared_normal S

namespace GradedMark

variable {hρ : Covers s ρ}
  (hn : Normal s (SquareRoot.root S.space S.sig.kind))
  (hc : Correction s (SquareRoot.root S.space S.sig.kind))

include hn hc in
theorem below (hρ : Covers s ρ) {Y : KGroup s xs} (hw : MultiplicityFree w)
    (hy : (Y,w) ∈ paired s (orbitRanks S.space xs) S.sig.kind (SquareRoot.root S.space S.sig.kind))
    (hf : Cycle.Valid s ρ xs v)
    (hb : (Stabilizer.associated ((orbitRanks_placed S.space xs).index s) hρ).value v ≤ Y) :
    ∃ u, GradedMark hρ xs v u ∧ u ≤ w := by
  obtain ⟨hN,⟨_,hh⟩,a,he,d,hd⟩ := Cycle.valid_iff.mp hf
  rw [← he] at hb
  let J := (orbitRanks_placed S.space xs).index s
  obtain ⟨hp,hle,_⟩ :=
    below_pair J (FamilyBounds.kind S) hc hn hρ hd hh hy hb (fun i ↦ hw.weak_le_one i)
  rw [he] at hp hle
  exact ⟨_,⟨hw.of_le hle (fun i ↦ (paired_component hp i).1),hf,hp⟩,hle⟩

include hn hc in
theorem change (h : GradedMark hρ xs (z ∘ ρ) w) (e : s.rep = t.rep)
    (hn' : Normal t (SquareRoot.root S.space S.sig.kind))
    (hc' : Correction t (SquareRoot.root S.space S.sig.kind))
    (hτ : Covers t τ) {a : Compatible s z} (ha : a.Algebraic) :
    GradedMark hτ xs (z ∘ τ) w := by
  obtain ⟨hw,hv,hp⟩ := h
  obtain ⟨hN,⟨n,hh⟩,_⟩ := Cycle.valid_iff.mp hv
  let A := (orbitRanks_placed S.space xs).index s
  let B := (orbitRanks_placed S.space xs).index t
  have hr := FamilyBounds.kind S
  have hx := below_pair A hr hc hn hρ ha hh hp le_rfl (fun i ↦ hw.weak_le_one i)
  have hz : ((A.reduced hn).associated hρ).value (z ∘ ρ) = w :=
    paired_unique A hr hc hx.1 hp rfl
  obtain ⟨ht,_,h',_⟩ := change_pair e A B hr hn hc hn' hc' ha hρ hτ hh
    (change_compatible e a) hp le_rfl hw
  rw [hz] at h'
  exact ⟨hw,Cycle.valid_iff.mpr ⟨hN,⟨n,hh⟩,z,rfl,_,ht⟩,h'⟩

include hn hc in
theorem normalize (h : GradedMark hρ xs v w) (e : s.rep = t.rep)
    (hn' : Normal t (SquareRoot.root S.space S.sig.kind))
    (hc' : Correction t (SquareRoot.root S.space S.sig.kind)) (hτ : Covers t ρ) :
    GradedMark hτ xs v w := by
  obtain ⟨_,_,z,he,d,hd⟩ := Cycle.valid_iff.mp h.2.1
  rw [← he] at h ⊢
  exact h.change hn hc e hn' hc' hτ hd

omit [Module ℂ M] [IsScalarTower ℂ (Poly S.V) M] in
theorem equiv {N : Type} [AddCommGroup N] [Module (Poly S.V) N] [Module ℂ N]
    [IsScalarTower ℂ (Poly S.V) N] {u : K → N →+ N} (h : GradedMark hρ xs v w)
    (e : M ≃ₗ[Poly S.V] N) (he : ∀ k x, e (v k x) = u k (e x)) :
    GradedMark hρ xs u w := by
  let A := Stabilizer.associated ((orbitRanks_placed S.space xs).index s) hρ
  have hv : A.valid v := h.2.1
  obtain ⟨hu,eq⟩ := Mixed.value_equiv hv e he
  refine ⟨h.1,hu,?_⟩
  rw [← eq]
  exact h.2.2

end GradedMark

end BMSZ.AC
