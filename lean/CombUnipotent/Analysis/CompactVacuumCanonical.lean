import CombUnipotent.Analysis.CompactVacuumLine

/-! # Canonical compact lines for every standard signature -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}


namespace CompactLine

def ofLinear (h : Polar.Lie.Matched A.space S) (hl : S.kind ≠ .M) : CompactLine A := by
  classical
  refine ⟨fun k ↦ if unitaryGrade S.kind then gradeDet A k else 1,?_,?_,matched_phase h,?_,
    fun he ↦ (hl he).elim,fun he ↦ (hl he).elim⟩
  · simp [gradeDet_kernel (A := A) (map_one _)]
  · intro k hk l hl
    split
    · unfold gradeDet
      rw [map_mul,positive_mul _ _ hl,map_mul]
    rw [one_mul]
  rintro (he|he) g _
  · exact ite_eq_left (Or.inl he)
  exact ite_eq_left (Or.inr (Or.inr he))

namespace Metaplectic

variable (d : Metaplectic A)

open scoped Classical in
def root (k : H) : ℂ :=
  if hk : k ∈ Kernel.compact A.data.rep then (d.equiv ⟨k,hk⟩).val.2.val else 0

theorem root_apply (k : H) (hk : k ∈ Kernel.compact A.data.rep) :
    d.root k = (d.equiv ⟨k,hk⟩).val.2.val := by
  rw [root,dite_eq_left hk]

theorem root_square (k : H) (hk : k ∈ Kernel.compact A.data.rep) :
    d.root k ^ 2 = gradeDet A k := by
  rw [root_apply d k hk,(d.equiv ⟨k,hk⟩).property.2,d.over]
  rfl

theorem root_mul (k : H) (hk : k ∈ Kernel.compact A.data.rep) (l : H)
    (hl : l ∈ Kernel.compact A.data.rep) : d.root (k*l) = d.root k * d.root l := by
  rw [root_apply d k hk,root_apply d l hl,root_apply d _ ((Kernel.compact _).mul_mem hk hl)]
  exact congrArg (fun x : cover A.space ↦ x.val.2.val) (map_mul d.equiv ⟨k,hk⟩ ⟨l,hl⟩)

theorem root_one : d.root 1 = 1 := by
  rw [root_apply d _ (Kernel.compact _).one_mem]
  exact congrArg (fun x : cover A.space ↦ x.val.2.val) (map_one d.equiv)

theorem root_faithful (k : H) (he : A.data.rep k = 1) (hu : d.root k = 1) : k = 1 := by
  let v : Kernel.compact A.data.rep := ⟨k,ker_compact he⟩
  suffices v = 1 from congrArg Subtype.val this
  apply d.equiv.injective
  rw [map_one]
  apply Subtype.ext
  apply Prod.ext
  · rw [d.over]
    exact he
  apply Units.ext
  rw [root_apply d k (ker_compact he)] at hu
  exact hu

def line (h : Polar.Lie.Matched A.space S) (hm : S.kind = .M) : CompactLine A where
  value := d.root
  one := d.root_one
  mul := d.root_mul
  phase := matched_phase h
  det := by simp [hm]
  square _ := d.root_square
  genuine _ := d.root_faithful

end Metaplectic

def canonical (h : Polar.Lie.Matched A.space S)
    (d : S.kind = .M → Metaplectic A) : CompactLine A :=
  if hm : S.kind = .M then (d hm).line h hm else ofLinear h hm

theorem unique (a b : CompactLine A) (hu : unitaryGrade S.kind)
    (hs : Function.Surjective A.data.rep) {k : H} (hk : k ∈ Kernel.compact A.data.rep) :
    a.value k = b.value k := by
  by_cases hm : S.kind = .M
  · obtain ⟨z,w,hz,hw,rfl⟩ := a.square_deck hu hs hk
    have he : a.value z = b.value z := by
      by_cases he : z = 1
      · rw [he,a.one,b.one]
      rw [a.deck hm hz he,b.deck hm hz he]
    have hw' := (Kernel.compact A.data.rep).mul_mem hw hw
    rw [a.mul _ (ker_compact hz) _ hw',b.mul _ (ker_compact hz) _ hw',he,
      a.mul _ hw _ hw,b.mul _ hw _ hw,← sq,← sq,a.square hm w hw,b.square hm w hw]
  have hc : S.kind = .C ∨ S.kind = .Dstar := hu.imp_right (fun h ↦ h.resolve_left hm)
  rw [a.det hc _ hk,b.det hc _ hk]

end CompactLine
end BMSZ.Analysis.Symplectic.Two
