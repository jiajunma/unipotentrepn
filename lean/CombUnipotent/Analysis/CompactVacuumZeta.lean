import CombUnipotent.Analysis.CompactVacuumSplitting

/-! # Exact square of the signed character on every compact pair -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}


namespace Fock

theorem inactive_phase (p : Polar.Lie.Matched A.space S) (h : ¬ unitaryGrade S.kind) :
    A.space.d = 1 := by
  rw [p.d]
  cases he : S.kind <;> simp_all [Polar.Lie.grading,unitaryGrade]

theorem active_square (a : CompactLine A) (hu : unitaryGrade S.kind)
    {v e : ℤ} (hp : Power S.kind v e) {k} (hk : k ∈ Kernel.compact A.data.rep) :
    (a.value k ^ e) ^ 2 = gradeDet A k ^ v := by
  have he : (a.value k ^ e) ^ 2 = (a.value k ^ 2) ^ e := by
    rw [← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul,mul_comm e]
  by_cases hm : S.kind = .M
  · rw [he,a.square hm _ hk,hp.1 hm]
  have hc : S.kind = .C ∨ S.kind = .Dstar := hu.imp_right (fun h ↦ h.resolve_left hm)
  rw [he,a.det hc _ hk,hp.2 hm,zpow_mul]; norm_num

variable (d : A.space.IsHoweDual X.space)
  (p : Polar.Lie.Matched A.space S) (q : Polar.Lie.Matched X.space T)
  (ht : Matching S T) (a : CompactLine A) (b : CompactLine X)
  {k : H} {l : G}

include p q ht in
theorem left_square (hk : k ∈ Kernel.compact A.data.rep) :
    (a.value k ^ (-exponent S.kind (imbalance T))) ^ 2 =
      squareValue d (A.data.rep k) 1 hk X.space.compactGroup.one_mem := by
  by_cases hu : unitaryGrade S.kind
  · rw [square_left_active d _ hk (a.phase hu),active_square a hu (power_matching ht hu).neg hk,
      q.signature,imbalance,neg_sub]
    rfl
  rw [square_left_inactive d _ hk (inactive_phase p hu),exponent_zero hu,neg_zero,zpow_zero,one_pow]

include p q ht in
theorem right_square (hl : l ∈ Kernel.compact X.data.rep) :
    (b.value l ^ (exponent T.kind (imbalance S))) ^ 2 =
      squareValue d 1 (X.data.rep l) A.space.compactGroup.one_mem hl := by
  by_cases hu : unitaryGrade T.kind
  · rw [square_right_active d _ hl (b.phase hu),active_square b hu (power_matching ht.symm hu) hl,
      p.signature]
    rfl
  rw [square_right_inactive d _ hl (inactive_phase q hu),exponent_zero hu,zpow_zero,one_pow]

include p q ht in
theorem zeta_square (hk : k ∈ Kernel.compact A.data.rep) (hl : l ∈ Kernel.compact X.data.rep) :
    zeta a b k l ^ 2 = squareValue d (A.data.rep k) (X.data.rep l) hk hl := by
  rw [zeta,mul_pow,left_square d p q ht _ hk,right_square d p q ht _ hl]
  exact (square_product d (A.data.rep k) (X.data.rep l) hk hl).symm

end Fock
end BMSZ.Analysis.Symplectic.Two
