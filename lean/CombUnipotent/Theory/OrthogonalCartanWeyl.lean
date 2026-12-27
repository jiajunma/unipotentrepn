import CombUnipotent.Theory.OrthogonalCartanNative

/-! # The real and compact conjugacy tests are the signed Weyl test -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open Analysis (Kind)
open GoodUnitary (Slots)
open FineMatrix (Frame)
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted special)
open GenuineCartan (block block_apply)
variable {s : Kind} {n : ℕ} {b : DualPart} {S : ClassicalGroup} (d : S.CoverData)
    (hm : S.sig.kind ≠ .M) {F : Frame S.space n} (B : Basis F (spare s))

def auto (g : SignedPerm (Fin n)) : Torus n ≃* Torus n where
  toFun := pull g
  invFun := pull g⁻¹
  left_inv t := by rw [← SplitVogan.pull_mul,mul_inv_cancel,SplitVogan.pull_one]
  right_inv t := by rw [← SplitVogan.pull_mul,inv_mul_cancel,SplitVogan.pull_one]
  map_mul' := map_mul _

def RealConjugate (χ ψ : Character n) : Prop :=
  ∃ σ : Torus n ≃* Torus n,
    (∃ w : special S, ∀ t, w * includeH d hm B t = includeH d hm B (σ t) * w) ∧
    ψ = χ.comp σ.toMonoidHom

variable (hs : s = .B ∨ s = .C ∨ s = .D)
include hs

theorem full (σ : Torus n ≃* Torus n) :
    (∃ w : special S, ∀ t, w * includeH d hm B t = includeH d hm B (σ t) * w) ↔
    ∃ g ∈ splitWeyl s n, σ = auto g := by
  constructor
  · rintro ⟨w,hw⟩
    have hc : CarriesAxis (matrix B w) σ := by
      intro t
      have he := congrArg (matrix B) (hw t)
      rw [map_mul,map_mul,projects,projects] at he
      exact he
    obtain ⟨g,hg,he⟩ := (normalizer hs σ).mp ⟨_,matrix_det B w,hc⟩
    exact ⟨g,hg,MulEquiv.ext he⟩
  rintro ⟨g,hg,rfl⟩
  obtain ⟨k,hk⟩ := realizes d hm B hs hg
  exact ⟨k.val,hk⟩

theorem compact_iff (σ : Torus n ≃* Torus n) :
    (∃ w : special S, ∀ t, w * includeH d hm B t = includeH d hm B (σ t) * w) ↔
    ∃ k : (restricted S).compact, ∀ t,
      k.val * includeH d hm B t = includeH d hm B (σ t) * k.val := by
  constructor
  · intro hw
    obtain ⟨g,hg,rfl⟩ := (full d hm B hs σ).mp hw
    exact realizes d hm B hs hg
  rintro ⟨k,hk⟩
  exact ⟨k.val,hk⟩

theorem comparison (χ ψ : Character n) :
    RealConjugate d hm B χ ψ ↔ (SplitVogan.relation s n).r χ ψ := by
  constructor
  · rintro ⟨σ,hw,he⟩
    obtain ⟨g,hg,rfl⟩ := (full d hm B hs σ).mp hw
    exact ⟨g,hg,he⟩
  rintro ⟨g,hg,he⟩
  exact ⟨auto g,(full d hm B hs _).mpr ⟨g,hg,rfl⟩,he⟩

end BMSZ.Theory.OrthogonalCartan
