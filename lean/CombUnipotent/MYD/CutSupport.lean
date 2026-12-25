import CombUnipotent.MYD.FixedForm

/-! # Supports of the two single-box truncations in Section 11.3 -/

namespace ACResult
open BMSZ.Orbit.SYD
variable {L R : ACResult} {a b j k : ℤ} {e : Fin 2} {r : ℤ × ILS} {n : ℕ} {p : Bool}

def cut (L : ACResult) (p : Bool) := if p then L.truncPlus else L.truncMinus

def live (p : Bool) (z : ℤ × ℤ) : Prop := if p then 0 < z.1 else 0 < z.2

def dec (p : Bool) (z : ℤ × ℤ) : ℤ × ℤ := if p then (z.1-1,z.2) else (z.1,z.2-1)

theorem mem_cut :
    r ∈ L.cut p ↔ ∃ c z F, (c,z :: F) ∈ L ∧ live p z ∧ r = (c,dec p z :: F) := by
  cases p <;> simp only [cut,live,dec,Bool.false_eq_true,↓reduceIte,truncPlus,truncMinus,
    List.mem_filterMap] <;> constructor
  all_goals
    first
    | rintro ⟨⟨c,(_|⟨⟨u,v⟩,F⟩)⟩,hm,he⟩
      · contradiction
      · refine ⟨c,(u,v),F,hm,?_⟩
        simp only at he
        split at he
        · exact ⟨by dsimp; omega,(Option.some.inj he).symm⟩
        · contradiction
    | rintro ⟨c,⟨u,v⟩,F,hm,ha,rfl⟩
      exact ⟨_,hm,by dsimp only; split <;> simp_all; omega⟩

theorem mem_dec {c : ℤ} {z : ℤ × ℤ} {F : ILS} :
    (c,dec p z :: F) ∈ L.cut p ↔ (c,z :: F) ∈ L ∧ live p z := by
  rw [mem_cut]
  constructor
  · rintro ⟨d,t,G,hm,ha,he⟩
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    obtain ⟨hh,rfl⟩ := List.cons.inj h
    have : z = t := by cases p <;> simpa [dec,Prod.ext_iff] using hh
    subst t; exact ⟨hm,ha⟩
  · rintro ⟨hm,ha⟩; exact ⟨c,z,F,hm,ha,rfl⟩

theorem cut_ne : L.cut p ≠ [] ↔ ∃ r ∈ L, live p (mark r.2) := by
  cases p
  · exact truncMinus_ne_iff _
  · exact truncPlus_ne_iff _

theorem cut_mem_transfer (hp : (L.cut p).Perm (R.cut p)) (hr : r ∈ L) (ha : live p (mark r.2)) :
    r ∈ R := by
  rcases r with ⟨c,(_|⟨z,F⟩)⟩
  · cases p <;> simp [live,mark] at ha
  · exact (mem_dec.mp (hp.mem_iff.mp (mem_dec.mpr ⟨hr,ha⟩))).1

theorem Width.cut (h : L.Width n) (p : Bool) : (L.cut p).Width n := by
  intro r hr
  obtain ⟨c,z,F,hm,_,rfl⟩ := mem_cut.mp hr
  exact h (c,z::F) hm

theorem UnitCoeffs.cut (h : L.UnitCoeffs) (p : Bool) : (L.cut p).UnitCoeffs := by
  cases p
  · exact h.truncMinus
  · exact h.truncPlus

theorem mem_family :
    r ∈ L.family a b e ↔ 0 ≤ a ∧ 0 ≤ b ∧
      ∃ z ∈ L, (z.1, ILS.outerPost ((a,b) :: z.2) e) = r := by
  by_cases h : 0 ≤ a ∧ 0 ≤ b
  · by_cases he : e = 1 <;>
      simp [family,h,he,twistBD,augment,ILS.outerPost,ILS.augment,Function.comp_def]
  · simp only [family,ite_eq_right h,List.not_mem_nil]
    tauto

theorem mark_family (hr : r ∈ L.family a b e) :
    mark r.2 = (a, if e = 1 then -b else b) := by
  obtain ⟨_,_,z,_,rfl⟩ := mem_family.mp hr
  exact ILS.mark_post _ _

theorem mem_both (h : 0 < a) (k : 0 < b) (hl : L ≠ []) :
    ∃ r ∈ L.family a b 0, 0 < (mark r.2).1 ∧ 0 < (mark r.2).2 := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hl
  exact ⟨_,mem_family.mpr ⟨h.le,k.le,z,hz,rfl⟩,h,k⟩

theorem UnitCoeffs.cmAugment (h : L.UnitCoeffs) (j k : ℤ) :
    (L.cmAugment j k).UnitCoeffs := by
  intro r hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  exact h z hz

theorem Width.cmAugment (h : L.Width n) (j k : ℤ) : (L.cmAugment j k).Width (n+1) := by
  intro r hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  simp only [ILS.charTwistCM,List.length_mapIdx,ILS.augment,List.length_cons,h _ hz]

/-- A term surviving both tests has strictly negative first coordinate at
length two after the minus truncation, augmentation and relative twist. -/
theorem opposite_twists (hj : j = k+1)
    (hh : ∃ r ∈ L, 0 < (mark r.2).1 ∧ 0 < (mark r.2).2) :
    ∃ z ∈ L.truncMinus.cmAugment j 0, z ∉ R.truncPlus.cmAugment k 0 := by
  obtain ⟨⟨c,(_|⟨a,F⟩)⟩,hr,h₁,h₂⟩ := hh
  · exact (lt_irrefl _ h₁).elim
  change 0 < a.1 at h₁
  have hm : (c,dec false a :: F) ∈ L.truncMinus := (mem_dec (p := false)).mpr ⟨hr,h₂⟩
  refine ⟨_,List.mem_map_of_mem (f := fun r : ℤ × ILS ↦
    (r.1,ILS.charTwistCM (ILS.augment (0,0) r.2) j)) hm,?_⟩
  intro hz
  obtain ⟨r,ht,he⟩ := List.mem_map.mp hz
  obtain ⟨d,t,G,_,ha,rfl⟩ := (mem_cut (p := true)).mp ht
  have ht' := congrArg Prod.snd he
  simp only [ILS.augment] at ht'
  rw [hj,add_comm k,ILS.charTwistCM_add] at ht'
  have hu := ILS.charTwistCM_injective k ht'
  have hs := congrArg (fun X : ILS ↦ (mark X.tail).1) hu
  change 0 < t.1 at ha
  simp [mark,dec,ILS.charTwistCM,List.mapIdx_cons,ILS.charTwistCMRow] at hs
  omega

end ACResult
