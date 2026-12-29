import CombUnipotent.Homogeneous.DoubleRankRoute

/-! # Recover a naive intermediate diagram and its incidence from the prescribed signature -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E Z : SYD} {b : Analysis.Kind} {a p q : Signs}

/-- The intermediate signature recovers the inserted rows in a
naive first step. In particular the absence test depends on the
two coordinates separately. -/
theorem through_grows (h : Situation b xs E) (hn : (cols E).sum = xs.tail.sum)
    (hp : p.1 + p.2 = xs.sum) :
    through b xs E p Z ↔ base E ≤ p ∧ RowOK b (p - base E) ∧
      Descends Z ((p - base E) :: E) := by
  constructor
  · rintro ⟨F,ht,hf,hp',hd,hz⟩
    obtain ⟨hl,hr,he⟩ := (grows_iff h hn ht hf hp').mp hd
    exact ⟨hl,hr,descent_source_label hz he⟩
  rintro ⟨hl,hr,hz⟩
  have he := SYD.sub_add hl
  exact ⟨(p - base E) :: E,⟨hr,h.typed⟩,h.grow_shape (by omega) hp he,
    (sig_cons _ _).trans ((add_comm _ _).trans he),grows _ _,hz⟩

/-- A specified insertion on the first step reduces the two
incidence conditions to the second descent alone. -/
theorem through_grows_eq (h : Situation b xs E) (hn : (cols E).sum = xs.tail.sum)
    (hp : p.1 + p.2 = xs.sum) (ha : RowOK b a) (hs : base E + a = p) :
    through b xs E p Z ↔ Descends Z (a :: E) := by
  rw [through_grows h hn hp,sub_of_add hs,and_iff_right (le_of_add hs),and_iff_right ha]

/-- A size-one complement is possible exactly in types C and M.
In those two types both coordinates of the target signature
equal half its dimension. -/
theorem balanced_signature (hc : b = .C ∨ b = .M) (ht : Typed b F)
    (hp : Partition (orthogonal b) xs) (hf : HasShape F xs) :
    sig F = eqPair (xs.sum / 2) := by
  have he := ht.balanced (by rcases hc with rfl | rfl <;> rfl)
  have := (sig_total F).trans (hf.size hp.sorted)
  ext <;> dsimp [eqPair] <;> omega

theorem cm_cut (h : Situation b xs E) (ho : b = .C ∨ b = .M) (he : (cols E).sum ≠ xs.tail.sum)
    (ha : a ≤ hd E) (hu : a.1 + a.2 = 1) :
    Typed b ((0,0) :: remove E a) ∧ HasShape ((0,0) :: remove E a) xs := by
  have hd' : (cols E).sum - xs.tail.sum = 1 := by
    have := h.good.le
    have := h.good.extra
    omega
  refine ⟨⟨ok_zero _,?_,h.typed.tail⟩,h.cut_shape hd' ha hu⟩
  rcases ho with rfl|rfl <;> simp [RowOK,oddFree,quaternionic,Analysis.Kind.dual]

theorem through_cuts (h : Situation b xs E) (hn : (cols E).sum ≠ xs.tail.sum)
    (hc : b = .C ∨ b = .M) :
    through b xs E (eqPair (xs.sum / 2)) Z ↔ ∃ a : Signs,
      a ≤ hd E ∧ a.1 + a.2 = 1 ∧ Descends Z ((0,0) :: remove E a) := by
  constructor
  · rintro ⟨F,_,hf,_,hd',hz⟩
    obtain ⟨a,ha,hu,he⟩ := (cuts_iff h hn hf).mp hd'
    exact ⟨a,ha,hu,descent_source_label hz he⟩
  rintro ⟨a,ha,hu,hz⟩
  obtain ⟨ht,hf⟩ := cm_cut h hc hn ha hu
  exact ⟨_,ht,hf,balanced_signature hc ht h.part hf,
    (cuts_iff h hn hf).mpr ⟨a,ha,hu,rfl⟩,hz⟩

end BMSZ.Homogeneous
