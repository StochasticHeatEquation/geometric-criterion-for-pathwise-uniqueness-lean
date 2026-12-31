import Unified.Local20.Commute
import Unified.Local20.InitialHeat
import Unified.Local20.Comparison

/-!
Review 56: an actual weighted mild field with a spatially supported
coefficient also satisfies the unweighted equation on the *same* noise.
Integrability concerns the spacetime L² norm, not its square.
-/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b X : Ω → Field} {S : Ω → Conv.Space}
    {M : ℝ≥0 → Ω → Conv.Space} {L : ℝ≥0 → Ω → Hilbert}

def RawMild (P : Measure Ω) (S : Ω → Conv.Space) (M : ℝ≥0 → Ω → Conv.Space) (X : Ω → Field) :=
  ∀ᵐ ω ∂P, (S ω + M 1 ω : Conv.Space) =ᵐ[slab] X ω

theorem unweight_eq (hu : Mild P (fun ω => restrictHeat (S ω)) L X)
    (he : ∀ᵐ ω ∂P, ∀ t, restrictHeat (M t ω) = L t ω) : RawMild P S M X := by
  filter_upwards [hu,he] with ω hw hj
  rw [← hj 1,← map_add] at hw
  filter_upwards [hw,restrictHeat_ae (S ω + M 1 ω),slab_time_ae] with p hp hq ht
  exact mul_left_cancel₀ (weight_pos ht.2 p.2).ne' (hq.symm.trans hp)

theorem unweighted_norm (hs : Integrable S P) (hm : Integrable (M 1) P)
    (hu : RawMild P S M X) :
    (∀ᵐ ω ∂P, MemLp (X ω) 2 slab) ∧ (∫⁻ ω, eLpNorm (X ω) 2 slab ∂P) < ∞ := by
  constructor
  · filter_upwards [hu] with ω hw
    exact ((Lp.memLp (S ω + M 1 ω)).mono_measure slab_le).ae_eq hw
  · refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hs.add hm).hasFiniteIntegral
    filter_upwards [hu] with ω hw
    rw [← eLpNorm_congr_ae hw,Pi.add_apply,Lp.eNorm_def]
    exact eLpNorm_mono_measure _ slab_le

/-- The unweighted integral has an integrable path maximum and terminal
vector. The full unweighted field is L¹(Ω;L²) on the physical slab. -/
structure Unweighted (P : Measure Ω) (S : Ω → Conv.Space)
    (M : ℝ≥0 → Ω → Conv.Space) (X : Ω → Field) : Prop where
  mild : RawMild P S M X
  maximum : (∫⁻ ω, Tail.maximum 0 1 M ω ∂P) < ∞
  terminal : Integrable (M 1) P
  mem : ∀ᵐ ω ∂P, MemLp (X ω) 2 slab
  mean : (∫⁻ ω, eLpNorm (X ω) 2 slab ∂P) < ∞

private theorem unweight [IsProbabilityMeasure P] (hs : Integrable S P)
    (hu : Mild P (fun ω => restrictHeat (S ω)) L X)
    (he : ∀ᵐ ω ∂P, ∀ t, restrictHeat (M t ω) = L t ω)
    (ha : Adapted F M) (hz : ∀ᵐ ω ∂P, ∀ s ≤ (0:ℝ≥0), M s ω = 0)
    (hmax : (∫⁻ ω, Tail.maximum 0 1 M ω ∂P) < ∞) : Unweighted P S M X := by
  have hm : Integrable (M 1) P := by
    refine ⟨((ha 1).mono (F.le _) le_rfl).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hmax
    filter_upwards [Tail.maximum_eq hz 1] with ω hw
    rw [hw]
    exact le_iSup₂_of_le 1 le_rfl le_rfl
  have h := unweight_eq hu he
  have hi := unweighted_norm hs hm h
  exact ⟨h,hmax,hm,hi.1,hi.2⟩

variable {ι κ : Type*} [Countable ι] [Countable κ] {e : HilbertBasis ι ℝ Hilbert}
    (d : HilbertBasis κ ℝ Conv.Space)
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {B N : ℝ}

theorem walsh_unweighted {W : WhiteNoise P F}
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hb : Coefficient P B b) (hs : Supported P N b)
    (hx : FiniteWeighted P 2 X) (pb : Tail.Pred F (readField b))
    (px : Tail.Pred F (readField X)) (hi : Integrable S P)
    (hu : Mild P (fun ω => restrictHeat (S ω)) L X)
    (hl : Tail.Walsh W e (driver_pred (linear_pred pb px))
      (linear_clock_finite (by norm_num) le_rfl hB hb hx) L) :
    ∃ M, Tail.Walsh W d (raw_pred (linear_pred pb px))
      (compact_clock (by norm_num) le_rfl hB hN hb hs hx).1 M ∧ Unweighted P S M X := by
  have hc := compact_clock (by norm_num) le_rfl hB hN hb hs hx
  obtain ⟨M,j⟩ := Tail.walsh_exists d W (raw_pred (linear_pred pb px)) hc.1
  refine ⟨M,j,unweight hi hu (walsh_commute (p := linear_pred pb px) j hl) j.1 j.zero ?_⟩
  have hm := j.gaussian_maximal_clock (G := univ) MeasurableSet.univ (q := 1) le_rfl
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hm
  exact hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.2)

theorem jump_unweighted_set {A : Set Stable.Point} (hA : MeasurableSet A) {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hb : Coefficient P B b) (hs : Supported P N b)
    (hx : FiniteWeighted P 2 X)
    (pb : Tail.Pred F (readField b)) (px : Tail.Pred F (readField X)) (hi : Integrable S P)
    (hu : Mild P (fun ω => restrictHeat (S ω)) L X)
    (hl : Tail.Jump e D (driver (linearInput b X)) 0 1 A L) :
    ∃ M, Tail.Jump d D (rawDriver (linearInput b X)) 0 1 A M ∧ Unweighted P S M X := by
  have hc := compact_clock α.property.1 α.property.2.le hB hN hb hs hx
  have hf := linear_clock_finite α.property.1 α.property.2.le hB hb hx
  have p := linear_pred pb px
  obtain ⟨M,j⟩ := Tail.jump_exists d D (raw_pred p) hA hc.1
  refine ⟨M,j,unweight hi hu (jump_commute_set hA p hc.1 hf j hl) j.1 j.zero ?_⟩
  have hm := j.moment (raw_pred p) hA (G := univ) MeasurableSet.univ
    (q := 1) le_rfl α.property.1
  simp only [Measure.restrict_univ,ENNReal.rpow_one] at hm
  exact hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.2)

theorem jump_unweighted {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hb : Coefficient P B b) (hs : Supported P N b)
    (hx : FiniteWeighted P 2 X)
    (pb : Tail.Pred F (readField b)) (px : Tail.Pred F (readField X)) (hi : Integrable S P)
    (hu : Mild P (fun ω => restrictHeat (S ω)) L X)
    (hl : Tail.Jump e D (driver (linearInput b X)) 0 1 univ L) :
    ∃ M, Tail.Jump d D (rawDriver (linearInput b X)) 0 1 univ M ∧ Unweighted P S M X :=
  jump_unweighted_set d MeasurableSet.univ hB hN hb hs hx pb px hi hu hl

end Unified.Local20

#check Unified.Local20.walsh_unweighted
#check Unified.Local20.jump_unweighted
#print axioms Unified.Local20.walsh_unweighted
#print axioms Unified.Local20.jump_unweighted
#print axioms Unified.Local20.jump_unweighted_set
