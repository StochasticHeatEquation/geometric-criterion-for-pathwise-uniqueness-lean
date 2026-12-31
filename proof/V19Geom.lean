import Dual8
import Unified.Theory06.Global

noncomputable section
open Unified.Theory06 Unified.Local19
open CertBoxes CertConversion CertLiteral SHEUnified.R1 SHEUnified.Group24
open CertOrdered CertPaper CertAmp MeasureTheory Finset CertTree
namespace V19Row
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Panel 0 is the cutoff. The remaining 55 indices use exactly
    the existing order of the positive panels. -/
def panelOf : (k : ℕ) → k < 56 → Panels
  | 0,_ => none
  | k+1,h => some ⟨k,by omega⟩

theorem positive_edge (k : ℕ) (hk : k ≤ 55) :
    Unified.Theory06.edge (k+1) = Unified.Local19.edge k := by
  induction k with
  | zero => rw [Unified.Theory06.cutoff,edge_initial]
  | succ k ih =>
    have h := ih (by omega)
    by_cases he : k < 50
    · rw [geometric he,edge_rule he,h]
    · rw [tenth (by omega : 51 ≤ k+1) (by omega : k+1 < 56),
        edge_tenth (by omega : 50 ≤ k),h]

theorem unit_of_mix {q : Panel} {t x : ℝ} (ht : UnitPt t) (e : mix t q.lo q.hi = x) :
    x ∈ q.interval ∧ localPt q x = t := by
  subst x
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold mix
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr q.lt.le)]
  · unfold mix
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr q.lt.le)]
  · unfold localPt
    apply (div_eq_iff q.width_pos.ne').mpr
    unfold Panel.width mix
    ring

theorem old_panel (k : ℕ) (hk : k < 56) {t v : ℝ} (ht : UnitPt t)
    (e : mix t (Unified.Theory06.edge k) (Unified.Theory06.edge (k+1)) = v) :
    v ∈ rangeV (panelOf k hk) ∧ unitV (panelOf k hk) v = t := by
  cases k with
  | zero =>
    rw [Unified.Theory06.cutoff,show Unified.Theory06.edge 0 = 0 from rfl] at e
    subst v
    change _ ∈ Set.Icc (0:ℝ) (1/2^30) ∧ _ * 2^30 = _
    refine ⟨⟨?_,?_⟩,?_⟩ <;> unfold mix <;> linarith [ht.1,ht.2]
  | succ k =>
    rw [positive_edge k (by omega),positive_edge (k+1) (by omega)] at e
    exact unit_of_mix (q := positivePanel ⟨k,by omega⟩) ht e

/-- The legacy leaf predicate needs replay also on leaves that do not
    contain the queried point. Its continuous bound is only local. -/
def replayTree (Y : Row) : Tree → Prop
  | .leaf A => Packed.Replay Y A
  | .split _ l r => replayTree Y l ∧ replayTree Y r

def atPoint (P : Row) (t x β l h a b : ℝ) (T : Tree) : Prop :=
  ∀ u w, UnitPt u → UnitPt w → mix u l h = x → mix w a b = β →
    ∀ A s z, AtLeaf T u w A s z → ∀ j < 15,
      P (label j) + (if j = 0 then 1/2^28 else 0) ≤ poly A t s z j / 2^38

private theorem loPt {u : ℝ} (h : UnitPt u) : UnitPt (u/2) :=
  ⟨by linarith [h.1],by linarith [h.2]⟩
private theorem hiPt {u : ℝ} (h : UnitPt u) : UnitPt ((1+u)/2) :=
  ⟨by linarith [h.1],by linarith [h.2]⟩
private theorem mixLo (u l h : ℝ) : mix (u/2) l h = mix u l ((l+h)/2) := by
  unfold mix
  ring
private theorem mixHi (u l h : ℝ) : mix ((1+u)/2) l h = mix u ((l+h)/2) h := by
  unfold mix
  ring

theorem legacy_tree {Y P : Row} {t x β l h a b : ℝ} {T : Tree}
    (replay : replayTree Y T) (point : atPoint P t x β l h a b T) :
    LocalTests Y P t x β l h a b := by
  induction T generalizing l h a b with
  | leaf A =>
    refine LocalTests.leaf (A := A) replay ?_
    intro u w hu hw ex eb
    exact point u w hu hw ex eb A u w (.here A hu hw)
  | split d L R iL iR =>
    rw [replayTree] at replay
    cases d with
    | x =>
      refine .first (iL replay.1 ?_) (iR replay.2 ?_)
      · intro u w hu hw ex eb A s z e
        exact point (u/2) w (loPt hu) hw ((mixLo u l h).trans ex) eb A s z
          (.next .x false L R hu hw e)
      · intro u w hu hw ex eb A s z e
        exact point ((1+u)/2) w (hiPt hu) hw ((mixHi u l h).trans ex) eb A s z
          (.next .x true L R hu hw e)
    | y =>
      refine .second (iL replay.1 ?_) (iR replay.2 ?_)
      · intro u w hu hw ex eb A s z e
        exact point u (w/2) hu (loPt hw) ex ((mixLo w a b).trans eb) A s z
          (.next .y false L R hu hw e)
      · intro u w hu hw ex eb A s z e
        exact point u ((1+w)/2) hu (hiPt hw) ex ((mixHi w a b).trans eb) A s z
          (.next .y true L R hu hw e)

#print axioms positive_edge
#print axioms unit_of_mix
#print axioms old_panel
#print axioms legacy_tree
end V19Row
