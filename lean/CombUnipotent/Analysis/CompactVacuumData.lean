import CombUnipotent.Analysis.CompactVacuumZeta

/-! # Minimal phase data on the two compact factors -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}

variable {l : ℕ} [TopologicalSpace H] [TopologicalSpace G]
  {B : Oscillator (H × G) l} (D : DualPair A X B)
  {h h' : H} {g g' : G}


namespace Fock

/-- We prescribe squares, a deck sign in metaplectic rank zero, and
one splitting sign per nonempty real orthogonal grade. -/
structure Data (D : DualPair A X B) : Prop where
  square : ∀ k l, ∀ (hk : (A.data.rep k).val ∈ A.space.compactGroup)
      (hl : (X.data.rep l).val ∈ X.space.compactGroup),
    B.vacuum (k,l) ^ 2 = squareValue D.howe (A.data.rep k) (X.data.rep l) hk hl
  first : Components A (fun k ↦ B.vacuum (k,1))
  last : Components X (fun l ↦ B.vacuum (1,l))
  zeroFirst : AtZero A (fun k ↦ B.vacuum (k,1)) (-exponent S.kind (imbalance T))
  zeroLast : AtZero X (fun l ↦ B.vacuum (1,l)) (exponent T.kind (imbalance S))

include D in
theorem left_mult : Mult A (fun k ↦ B.vacuum (k,1)) := by
  intro k hk l hl
  simpa using vacuum_mul D hk (Kernel.compact _).one_mem hl (Kernel.compact _).one_mem

include D in
theorem right_mult : Mult X (fun l ↦ B.vacuum (1,l)) := by
  intro k hk l hl
  simpa using vacuum_mul D (Kernel.compact _).one_mem hk (Kernel.compact _).one_mem hl

variable {D}
theorem Data.left_square (d : Data D) (hh : h ∈ Kernel.compact A.data.rep) :
    B.vacuum (h,1) ^ 2 = squareValue D.howe (A.data.rep h) 1 hh X.space.compactGroup.one_mem := by
  have e := d.square h 1 hh
  rw [map_one] at e
  exact e X.space.compactGroup.one_mem

theorem Data.right_square (d : Data D) (hg : g ∈ Kernel.compact X.data.rep) :
    B.vacuum (1,g) ^ 2 = squareValue D.howe 1 (X.data.rep g) A.space.compactGroup.one_mem hg := by
  have e := d.square 1 g
  rw [map_one] at e
  exact e A.space.compactGroup.one_mem hg

variable (p : Standard A) (q : Standard X)
  (ht : Matching S T) (a : CompactLine A) (b : CompactLine X)

include p q ht in
theorem Data.first_value (d : Data D) (hh : h ∈ Kernel.compact A.data.rep) :
    B.vacuum (h,1) = a.value h ^ (-exponent S.kind (imbalance T)) := by
  by_cases hu : unitaryGrade S.kind
  · apply active_standard a p hu _ (vacuum_one B) (left_mult D) d.zeroFirst (power_matching ht hu).neg _ hh
    intro k hk
    have he := (d.left_square hk).trans (square_left_active D.howe _ hk (a.phase hu))
    rw [q.matched.signature] at he
    rw [imbalance,neg_sub]
    exact he
  rw [exponent_zero hu,neg_zero,zpow_zero]
  apply inactive (inactive_phase p.matched hu) p.onto (p.faithful (fun e ↦ hu (.inr (.inl e))))
    _ (left_mult D) d.first _ hh
  intro k hk
  exact (d.left_square hk).trans (square_left_inactive D.howe _ hk (inactive_phase p.matched hu))

include p q ht in
theorem Data.last_value (d : Data D) (hg : g ∈ Kernel.compact X.data.rep) :
    B.vacuum (1,g) = b.value g ^ exponent T.kind (imbalance S) := by
  by_cases hu : unitaryGrade T.kind
  · apply active_standard b q hu _ (vacuum_one B) (right_mult D) d.zeroLast
      (power_matching ht.symm hu) _ hg
    intro k hk
    have he := (d.right_square hk).trans (square_right_active D.howe _ hk (b.phase hu))
    rw [p.matched.signature] at he
    exact he
  rw [exponent_zero hu,zpow_zero]
  apply inactive (inactive_phase q.matched hu) q.onto (q.faithful (fun e ↦ hu (.inr (.inl e))))
    _ (right_mult D) d.last _ hg
  intro k hk
  exact (d.right_square hk).trans (square_right_inactive D.howe _ hk (inactive_phase q.matched hu))

include p q ht in
theorem Data.normalized (d : Data D) : Normalized B a b := by
  intro k hk l hl
  rw [(vacuum_line D hk hl).1,vacuum_product D hk hl,
    d.first_value p q ht a hk,d.last_value p q ht b hl,zeta]

end Fock
end BMSZ.Analysis.Symplectic.Two
