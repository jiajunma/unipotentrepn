import CombUnipotent.MYD.ACInjectionRows

/-! # Recover one surviving family from a nonempty cut -/

namespace ACResult
open BMSZ.Orbit.SYD
variable {L R A B : ACResult} {z : ℤ × ℤ} {p : Bool} {a b : ℤ} {e : Fin 2}

/-- Keep exactly the terms with first mark z. -/
def atMark (L : ACResult) (z : ℤ × ℤ) : ACResult :=
  L.filter fun r ↦ decide (mark r.2 = z)

/-- One full nonempty family agrees, even if the other family was discarded. -/
def CommonMark (L R : ACResult) : Prop :=
  ∃ z, L.atMark z ≠ [] ∧ (L.atMark z).Perm (R.atMark z)

theorem commonMark_of_perm (hp : L.Perm R) (hn : L ≠ []) : L.CommonMark R := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hn
  exact ⟨mark r.2,fun hz ↦ List.not_mem_nil (a := r)
    (hz ▸ (show r ∈ L.atMark (mark r.2) from List.mem_filter.mpr ⟨hr,by simp⟩)),hp.filter _⟩

theorem commonMark_of_cut (hl : L.IsMultiplicityFree) (hr : R.IsMultiplicityFree)
    (hp : (L.cut p).Perm (R.cut p)) (hn : L.cut p ≠ []) : L.CommonMark R := by
  obtain ⟨r,h,ha⟩ := cut_ne.mp hn
  have nodup {A : ACResult} (hf : A.IsMultiplicityFree) : (A.atMark (mark r.2)).Nodup :=
    (show A.Nodup from (marks_nodup hf).of_map _).filter _
  refine ⟨mark r.2,?_,(List.perm_ext_iff_of_nodup (nodup hl) (nodup hr)).mpr ?_⟩
  · have hm : r ∈ L.atMark (mark r.2) := List.mem_filter.mpr ⟨h,by simp⟩
    exact List.ne_nil_of_mem hm
  · intro t
    simp only [atMark,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun ⟨ht,he⟩ ↦ ⟨cut_mem_transfer hp ht (he.symm ▸ ha),he⟩,
      fun ⟨ht,he⟩ ↦ ⟨cut_mem_transfer hp.symm ht (he.symm ▸ ha),he⟩⟩

theorem atMark_family (L : ACResult) (a b : ℤ) (e : Fin 2) (z : ℤ × ℤ) :
    (L.family a b e).atMark z =
      if (a, if e = 1 then -b else b) = z then L.family a b e else [] := by
  unfold atMark
  by_cases he : (a, if e = 1 then -b else b) = z
  · rw [ite_eq_left he]
    exact List.filter_eq_self.mpr fun r hr ↦ decide_eq_true ((mark_family hr).trans he)
  · rw [ite_eq_right he]
    exact List.filter_eq_nil_iff.mpr fun r hr ↦ by simp [mark_family hr,he]

theorem CommonMark.perm (h : (L.family a b e).CommonMark (R.family a b e)) :
    (L.family a b e).Perm (R.family a b e) := by
  obtain ⟨z,hn,hp⟩ := h
  rw [atMark_family] at hn
  rw [atMark_family,atMark_family] at hp
  by_cases he : (a, if e = 1 then -b else b) = z
  · simpa only [ite_eq_left he] using hp
  · exact (hn (ite_eq_right he)).elim

theorem CommonMark.branches {u v : ℤ} (hne : a ≠ u)
    (h : CommonMark (L.family a b e ++ A.family u v e)
      (R.family a b e ++ B.family u v e)) :
    ((L.family a b e).Perm (R.family a b e) ∧ L.family a b e ≠ []) ∨
    ((A.family u v e).Perm (B.family u v e) ∧ A.family u v e ≠ []) := by
  obtain ⟨z,hn,hp⟩ := h
  have hadd (C D : ACResult) : (C ++ D).atMark z = C.atMark z ++ D.atMark z :=
    List.filter_append _ _
  simp only [hadd,atMark_family] at hn hp
  by_cases he : (a, if e = 1 then -b else b) = z
  · have hu : (u, if e = 1 then -v else v) ≠ z := fun ha ↦ hne (congrArg Prod.fst (he.trans ha.symm))
    simp only [ite_eq_left he,ite_eq_right hu,List.append_nil] at hn hp
    exact .inl ⟨hp,hn⟩
  · simp only [ite_eq_right he,List.nil_append] at hn hp
    by_cases hu : (u, if e = 1 then -v else v) = z
    · simp only [ite_eq_left hu] at hp hn
      exact .inr ⟨hp,hn⟩
    · exact (hn (ite_eq_right hu)).elim

theorem CommonMark.permuted (h : L.CommonMark R) (hl : L.Perm A) (hr : R.Perm B) :
    A.CommonMark B := by
  obtain ⟨z,hn,hp⟩ := h
  have ha : (L.atMark z).Perm (A.atMark z) := hl.filter _
  exact ⟨z,fun hz ↦ hn (List.length_eq_zero_iff.mp (by rw [ha.length_eq,hz]; rfl)),
    ha.symm.trans (hp.trans (hr.filter _))⟩

theorem family_cancel (hn : L.family a b e ≠ [])
    (hp : (L.family a b e).Perm (R.family a b e)) : L.Perm R := by
  have hab := ((family_nonempty _ _ _ _).mp hn).2
  let f : ℤ × ILS → ℤ × ILS := fun r ↦ (r.1,(r.2.outerPost e).tail)
  have hs (A : ACResult) : (A.family a b e).map f = A := by
    by_cases he : e = 1 <;>
      simp [family,hab,f,augment,ILS.augment,ILS.outerPost,he,twistBD,List.map_map,
        Function.comp_def,ILS.twistBD_involutive]
  simpa only [hs] using hp.map f

end ACResult

namespace PBP
open ACResult
variable {τ σ : PBP} {L R A B : ACResult}

theorem recover_standard {e f : Fin 2} {n : ℕ}
    (hs : τ.paperTailSignature = σ.paperTailSignature) (he : τ.epsilon = σ.epsilon)
    (hh : (τ.standardCycle A e n).CommonMark (σ.standardCycle B f n)) :
    (A.pre e).Perm (B.pre f) := by
  have hg : τ.paperGammaTau = σ.paperGammaTau := by rw [paperGammaTau,paperGammaTau,hs]
  change CommonMark ((cmAugment (A.pre e) τ.paperGammaTau n).family
    τ.paperTailSignature.1 τ.paperTailSignature.2 τ.epsilon)
    ((cmAugment (B.pre f) σ.paperGammaTau n).family
      σ.paperTailSignature.1 σ.paperTailSignature.2 σ.epsilon) at hh
  rw [hs,he,hg] at hh
  apply cmAugment_inj σ.paperGammaTau n
  apply family_cancel _ hh.perm
  obtain ⟨z,hn,_⟩ := hh
  intro hz
  rw [hz] at hn
  exact hn rfl

theorem recover_split (hs : τ.paperTailSignature = σ.paperTailSignature)
    (he : τ.epsilon = σ.epsilon) (hh : L.CommonMark R)
    (hl : L.Perm (τ.plusCycle A ++ τ.minusCycle A))
    (hr : R.Perm (σ.plusCycle B ++ σ.minusCycle B)) :
    ∃ p, (A.cut p).Perm (B.cut p) ∧ A.cut p ≠ [] := by
  have hg : τ.paperGammaTau = σ.paperGammaTau := by rw [paperGammaTau,paperGammaTau,hs]
  have hc := hh.permuted hl hr
  unfold plusCycle minusCycle at hc
  rw [hs,he] at hc
  rcases hc.branches (by omega) with ⟨hp,hn⟩|⟨hp,hn⟩
  · have hp' := family_cancel hn hp
    change (A.truncPlus.cmAugment τ.paperGammaTau 0).Perm
      (B.truncPlus.cmAugment σ.paperGammaTau 0) at hp'
    rw [hg] at hp'
    exact ⟨true,cmAugment_inj _ _ hp',
      (cmAugment_ne _ τ.paperGammaTau 0).mp ((family_nonempty _ _ _ _).mp hn).1⟩
  · have hp' := family_cancel hn hp
    change (A.truncMinus.cmAugment τ.paperGammaTau 0).Perm
      (B.truncMinus.cmAugment σ.paperGammaTau 0) at hp'
    rw [hg] at hp'
    exact ⟨false,cmAugment_inj _ _ hp',
      (cmAugment_ne _ τ.paperGammaTau 0).mp ((family_nonempty _ _ _ _).mp hn).1⟩

end PBP
