import CombUnipotent.Homogeneous.PaddedIncidence
import CombUnipotent.Orbit.BundleMatching

/-! # Intermediate signed orbits through which the two moments factor -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E Z : SYD} {b : Analysis.Kind} {a p q : Signs}

/-- The two signed descents through the prescribed intermediate
signature. The diagram and both descents allow zero padding. -/
def through (b : Analysis.Kind) (xs : DualPart) (E : SYD) (p : Signs) (Z : SYD) : Prop :=
  ∃ F, Typed b F ∧ HasShape F xs ∧ sig F = p ∧ Descends F E ∧ Descends Z F

theorem descent_source_label (h : Descends Z F) (he : point F = point E) :
    Descends Z E := by
  obtain ⟨Y,hy,hf⟩ := h
  exact ⟨Y,by rw [← (fc_sig_congr he).2]; exact hy,hf.trans he⟩

theorem base_point (h : point E = point F) : base E = base F := by
  rw [base,base,(fc_sig_congr h).1,(fc_sig_congr h).2]

theorem grows (E : SYD) (a : Signs) : Descends (a :: E) E :=
  (show CutTail (0,0) E (a :: E) from
    ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,(remove_zero E).symm⟩).descends

/-- The signature determines the entire new first row group
in a naive step, with compatibility in the required type. -/
theorem grows_iff (h : Situation b xs E) (hn : (cols E).sum = xs.tail.sum)
    (ht : Typed b F) (hf : HasShape F xs) (hp : sig F = p) :
    Descends F E ↔ base E ≤ p ∧ RowOK b (p - base E) ∧
      point F = point ((p - base E) :: E) := by
  constructor
  · intro hd
    have hd' := second_deficit h.part hf (sig_total E) (le_of_add hd.cut.sign)
    rw [hn,Nat.sub_self] at hd'
    have hz : sig E - sig F.tail = (0,0) :=
      Prod.ext (Nat.add_eq_zero_iff.mp hd').1 (Nat.add_eq_zero_iff.mp hd').2
    have he := hd.cut.2
    rw [hz,remove_zero] at he
    have hs : base E + SYD.hd F = p := by
      rw [← base_point he,add_comm,← sig_cons,(fc_sig_congr (point_pad F)).2,hp]
    rw [sub_of_add hs]
    exact ⟨le_of_add hs,ht.head,(point_pad F).symm.trans (point_cons he _)⟩
  rintro ⟨_,_,he⟩
  exact descent_label (grows E _) he

/-- At defect one the signed cut is exactly the missing unit in
the first group of rows of the source. -/
theorem cuts_iff (h : Situation b xs E) (hn : (cols E).sum ≠ xs.tail.sum)
    (hf : HasShape F xs) :
    Descends F E ↔ ∃ a : Signs, a ≤ SYD.hd E ∧ a.1 + a.2 = 1 ∧
      point F = point ((0,0) :: remove E a) := by
  constructor
  · intro hd
    have h₁ := h.good.extra
    have h₂ := h.good.le
    have hd' := second_deficit h.part hf (sig_total E) (le_of_add hd.cut.sign)
    have hr := signed_rows hf
    have hr' := signed_rows (signed_tail hf)
    rw [first_tail,← h.good.balanced hn] at hr'
    have := rows_split F
    have hz : SYD.hd F = (0,0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
    refine ⟨_,hd.cut.1,by omega,?_⟩
    exact (point_pad F).symm.trans (by rw [hz]; exact point_cons hd.cut.2 _)
  rintro ⟨a,ha,_,he⟩
  exact (show CutTail a E F from ⟨ha,point_tail he⟩).descends

end BMSZ.Homogeneous
