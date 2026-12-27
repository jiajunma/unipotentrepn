import CombUnipotent.MYD.StarMarkTheta

/-! # A positive-defect obstruction to the printed (9.31) -/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
variable {s : Kind} {xs : DualPart} {E : ILS} {z : Signs} {k d : ℕ}

theorem generator_ne_zero (E : ILS) : generator E ≠ 0 := by simp [generator]

theorem markedFibre_of_coeff {v : MarkedCycle} (hv : v ∈ Submodule.span ℤ (markedFibre s xs z))
    (hn : v E.marked ≠ 0) : generator E ∈ markedFibre s xs z := by
  by_contra h
  apply hn
  clear hn
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F,ht,hs,hz,rfl⟩ := hx
    have hne : F.marked ≠ E.marked := fun he ↦
      h ⟨F,ht,hs,hz,by rw [generator,generator,he]⟩
    exact Finsupp.single_eq_of_ne hne.symm
  | zero => rfl
  | add _ _ _ _ hx hy => rw [add_apply,hx,hy,zero_add]
  | smul a _ _ hx => rw [smul_apply,hx,smul_zero]

theorem generator_span_iff :
    generator E ∈ Submodule.span ℤ (markedFibre s xs z) ↔ generator E ∈ markedFibre s xs z :=
  ⟨fun h ↦ markedFibre_of_coeff h (by simp [generator]),fun h ↦ Submodule.subset_span h⟩

namespace Theta

theorem cStarWith_span_iff (hp : Partition (orthogonal .Cstar) xs) (ht : Typed .Dstar E)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hz : z.1 + z.2 = xs.sum) (hn : cStarWith z k d (generator E) ≠ 0) :
    cStarWith z k d (generator E) ∈ Submodule.span ℤ (markedFibre .Cstar xs z) ↔ d = 2*k := by
  rw [← cStarWith_target_iff hp ht hs hz hn]
  rw [cStarWith_generator,cStarTerm,truncate_generator] at hn ⊢
  split at hn
  · next he =>
    by_cases hl : Augment.Legal .Cstar (bdWeight z.1 z.2 d E)
    · obtain ⟨a,hw,ha⟩ := (Augment.legal_iff _ _).mp hl
      rw [ite_eq_left he,hw,Augment.marked_generator ha,generator_span_iff]
    · exact (hn (by rw [(Augment.invalid hl).1,LinearMap.zero_apply])).elim
  · exact (hn (map_zero _)).elim

/-- The size of the first row group produced by the published correction.
The calculation applies to the ordinary orthogonal targets as well. -/
theorem bdWeight_printed_size {a : Signs} (hp : xs.SortedGE)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hz : z.1 + z.2 = xs.sum) (hw : bdWeight z.1 z.2 k E = Augment.double a) :
    a.1 + a.2 + second xs + 2*k = first xs := by
  have hh := hs.size (addFirst_sorted hp.pairwise.tail.sortedGE _)
  rw [DualPart.sum_addFirst] at hh
  have hr : first (cols E.unmark) = first (DualPart.addFirst (2*k) xs.tail) := hs 0
  rw [first_cols,first_addFirst,first_tail] at hr
  have ht := base_total E.unmark
  have := sum_split xs
  simp only [bdWeight,unmark_sig,unmark_fc,Augment.double,Prod.ext_iff] at hw
  simp only [base] at ht
  omega

/-- In the regular positive-defect range the printed augmentation vanishes. -/
theorem bdWeight_printed_regular (hp : xs.SortedGE)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hz : z.1 + z.2 = xs.sum) (hr : first xs = second xs) (hk : 0 < k) (s : Kind) :
    Augment.marked s (bdWeight z.1 z.2 k E) = 0 := by
  apply (Augment.invalid _).1
  intro hl
  obtain ⟨_,hw,_⟩ := (Augment.legal_iff _ _).mp hl
  have := bdWeight_printed_size hp hs hz hw
  omega

/-- An infinite family of zero orbits. The original and descended shapes are
both one column of height 4r, with k = 2r and δ = 4r. The printed term is a
nonzero generator of the zero-rank group. The repaired term has the required
shape and signature. No regularity assumption occurs in §9.5 before Prop. 9.4. -/
theorem cStar_printed_failure {r : ℕ} (hr : 0 < r) :
    let k := 2*r
    let z := eqPair k
    let xs := [2*k]
    let E : ILS := [intPair z]
    Partition (orthogonal .Cstar) xs ∧ RowOK .Cstar z ∧ z.1 + z.2 = xs.sum ∧
    generator E ∈ markedFibre .Dstar (DualPart.momentDescent xs (2*k)) z ∧
    cStarWith z k k (generator E) ∉ Submodule.span ℤ (markedFibre .Cstar xs z) ∧
    cStar z k (generator E) ∈ markedFibre .Cstar xs z := by
  intro k z xs E
  have ht : Typed .Dstar E := ⟨(allowed_int .Dstar z).mpr rfl,trivial⟩
  have hE : E.unmark = [z] := by simp [E]; rfl
  have hz : z.1 + z.2 = xs.sum := by simp [xs,z,eqPair,two_mul]
  have hc : cols E.unmark = xs := by rw [hE]; simp [cols,rows,xs,z,eqPair,two_mul]
  have hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail) := by
    intro i
    rw [hc]
    simp [xs,DualPart.addFirst,k,Nat.ne_of_gt hr]
  have hsig : sig E.unmark = z := by rw [hE]; simp [sig,fc]
  have hrow : RowOK .Cstar z := by simp [RowOK,oddFree,quaternionic,bothEven,z,eqPair,k]
  have hp : Partition (orthogonal .Cstar) xs := by
    rw [← hc,hE]
    exact SYD.Typed.partition (s := .Cstar) ⟨hrow,trivial⟩
  have hcut : E.contains ((k : ℤ),k) := by simp [ILS.contains,E,intPair,z,eqPair]
  have hweight (d : ℕ) : bdWeight z.1 z.2 d E =
      (2*((d : ℤ)-k),2*((d : ℤ)-k)) := by
    rw [bdWeight,unmark_sig,unmark_fc,hsig,hE]
    simp only [z,eqPair,fc,Prod.ext_iff]; omega
  have hbad : cStarWith z k k (generator E) ≠ 0 := by
    rw [cStarWith_generator,cStarTerm,truncate_generator,ite_eq_left hcut,
      show bdWeight z.1 z.2 k E = Augment.double (0,0) by
        rw [hweight]; simp [Augment.double],
      Augment.marked_generator (ok_zero _)]
    exact generator_ne_zero _
  have hgood : cStar z k (generator E) ≠ 0 := by
    rw [cStar,cStarWith_generator,cStarTerm,truncate_generator,ite_eq_left hcut,
      show bdWeight z.1 z.2 (2*k) E = Augment.double z by
        rw [hweight]; simp only [Augment.double,z,eqPair,Prod.ext_iff]; omega,
      Augment.marked_generator hrow]
    exact generator_ne_zero _
  exact ⟨hp,hrow,hz,⟨E,ht,hs,hsig,rfl⟩,mt (cStarWith_span_iff hp ht hs hz hbad).mp
    (by dsimp [k]; omega),(cStar_target hp ht hs hz).resolve_left hgood⟩

end Theta
end BMSZ.Orbit.MYD
