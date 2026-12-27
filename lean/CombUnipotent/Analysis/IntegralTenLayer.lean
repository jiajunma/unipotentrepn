import CombUnipotent.Analysis.IntegralTenHowe
import CombUnipotent.Analysis.StarCompactSubspace

/-! # Irreducible subquotients for the kernel argument after Lemma 10.8 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}

def over (M S : Invariant t) : Submodule ℂ M.val :=
  S.val.comap M.val.subtype

abbrev Layer (M S : Invariant t) := M.val ⧸ over M S

variable [IsTopologicalAddGroup X] (M S : Invariant t)

def onLayer (M S : Invariant t) : G →* (Layer M S →L[ℂ] Layer M S) where
  toFun g := (over M S).liftQL ((over M S).mkQL.comp (restricted t M.val M.prop.2 g)) (by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show t g x.val ∈ S.val from S.prop.2 g _ hx))
  map_one' := by
    ext z
    obtain ⟨x,rfl⟩ := (over M S).mkQ_surjective z
    change (over M S).mkQ (restricted t M.val M.prop.2 1 x) = (over M S).mkQ x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext z
    obtain ⟨x,rfl⟩ := (over M S).mkQ_surjective z
    let r := restricted t M.val M.prop.2
    change (over M S).mkQ (r (g*h) x) = (over M S).mkQ (r g (r h x))
    rw [map_mul]
    rfl

@[simp] theorem onLayer_mk (x : M.val) (g : G) :
    onLayer M S g ((over M S).mkQ x) =
      (over M S).mkQ (restricted t M.val M.prop.2 g x) := rfl

omit [IsTopologicalAddGroup X] in
theorem layer_nonzero (h : S < M) : Nontrivial (Layer M S) := by
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_lt (show S.val < M.val from h)
  let y : M.val := ⟨x,hx⟩
  have hq : y ∉ over M S := hn
  exact ⟨(over M S).mkQ y,0,mt (Submodule.Quotient.mk_eq_zero (over M S) (x := y)).mp hq⟩

/-- Pulling a closed subrepresentation of M/S back to M gives an intermediate
closed subrepresentation of the original full lift. -/
theorem simple (h : MaximalIn M S) :
    BMSZ.Analysis.Positive.Irreducible (fun g ↦ (onLayer M S g).toLinearMap) := by
  intro U hc hu
  let Q := over M S
  let L := U.comap Q.mkQ
  have hc' : IsClosed (L : Set M.val) := hc.preimage Q.continuous_mkQ
  let R : Invariant t :=
    ⟨L.map M.val.subtype,M.prop.1.isClosedMap_subtypeVal _ hc',by
      rintro g _ ⟨x,hx,rfl⟩
      exact ⟨restricted t M.val M.prop.2 g x,hu g _ hx,rfl⟩⟩
  have h₁ : S ≤ R := by
    intro x hx
    let y : M.val := ⟨x,h.1.le hx⟩
    have hq : Q.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    exact ⟨y,show Q.mkQ y ∈ U from hq.symm ▸ U.zero_mem,rfl⟩
  have h₂ : R ≤ M := by rintro _ ⟨x,_,rfl⟩; exact x.prop
  rcases h₂.eq_or_lt with he|he
  · right
    rw [eq_top_iff]
    intro z _
    obtain ⟨x,rfl⟩ := Q.mkQ_surjective z
    have hx : x.val ∈ R.val := by rw [he]; exact x.prop
    obtain ⟨y,hy,hxy⟩ := hx
    have hxy' : y = x := Subtype.ext hxy
    subst y
    exact hy
  · left
    have hh := h.2 R h₁ he
    rw [Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨x,rfl⟩ := Q.mkQ_surjective z
    have hx : x.val ∈ R.val := ⟨x,hz,rfl⟩
    rw [hh] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx

end InductionStep

end BMSZ.Analysis.SectionTen
