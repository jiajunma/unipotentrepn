import CombUnipotent.Theory.MixedParameterStage
import CombUnipotent.Theory.GoodParameterPosition

/-! # One atlas for all six towers in both parities -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {M : Models} (b : Catalog D M)
  (r : M.Registered D) (f : Key → Bool) (k : Key)

def extra : Set Stage := Set.range fun l ↦ stage b l (f l)

theorem separate {S R : Stage} (ha : S ∈ (b.charts r).models)
    (hb : R ∈ extra b f) (hx : S.rows = R.rows) (hs : S.sig.kind = R.sig.kind) : False := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨l,rfl⟩ := hb
  have h := b.input i
  rw [hx,hs,kind] at h
  exact l.mixed h

theorem same_key {i j : Key}
    (hx : (stage b i (f i)).rows = (stage b j (f j)).rows)
    (hs : (stage b i (f i)).sig.kind = (stage b j (f j)).sig.kind)
    (hz : (stage b i (f i)).signs = (stage b j (f j)).signs) : i = j := by
  rw [kind,kind] at hs
  rw [signs,signs] at hz
  exact Key.ext hx hs hz

def move {S : Stage} (h : stage b k (f k) = S) : S.G ≃* M.G S.sig.kind S.signs :=
  h ▸ (model b k).group

def coords {S : Stage} (h : S ∈ (b.charts r).models ∪ extra b f) :
    S.G ≃* M.G S.sig.kind S.signs :=
  if e : S ∈ (b.charts r).models then b.coords (S := S) e else
    let t : S ∈ extra b f := h.resolve_left e
    move b f t.choose t.choose_spec

def charts : Charts (M.tower r.stable) where
  models := (b.charts r).models ∪ extra b f
  fixed := by
    rintro S R (ha|ha) (hb|hb) hx hs hz
    · exact (b.charts r).fixed ha hb hx hs hz
    · exact (separate b r f ha hb hx hs).elim
    · exact (separate b r f hb ha hx.symm hs.symm).elim
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    rw [same_key b f hx hs hz]
  coords := coords b r f

theorem old_coords {S : Stage} (h : S ∈ (b.charts r).models) :
    (charts b r f).coords (Or.inl h) = (b.charts r).coords h := by
  change coords b r f (Or.inl h) = _
  unfold coords
  split
  · rfl
  · contradiction

theorem mixed_coords (h : stage b k (f k) ∈ (charts b r f).models) :
    (charts b r f).coords h = (model b k).group := by
  have hn : stage b k (f k) ∉ (b.charts r).models :=
    fun e ↦ separate b r f e ⟨k,rfl⟩ rfl rfl
  have hm {i : Key} (he : stage b i (f i) = stage b k (f k)) :
      move b f i he = (model b k).group := by
    obtain rfl := same_key b f (i := i) (j := k) (by rw [he]) (by rw [he]) (by rw [he])
    rfl
  change coords b r f h = _
  unfold coords
  rw [dite_eq_right hn]
  exact hm _

theorem position : Position (charts b r f) (stage b k (f k)) k.s k.z :=
  ⟨Or.inr ⟨k,rfl⟩,kind b k _,signs b k _⟩

theorem group {S : Stage} {s z} (u : Position (charts b r f) S s z) :
    u.group = align M (coords b r f (S := background S) u.valid) u.kind u.sign := by
  obtain ⟨_,rfl,rfl⟩ := u
  rfl

theorem same_group : (position b r f k).group = (model b k).chart := by
  rw [group]
  change align M (coords b r f (S := stage b k (f k)) _) (kind b k (f k)) (signs b k (f k)) = _
  exact congrArg (fun u ↦ align M u (kind b k (f k)) (signs b k (f k))) (mixed_coords b r f k (position b r f k).valid)

end BMSZ.Theory.MixedParameter
