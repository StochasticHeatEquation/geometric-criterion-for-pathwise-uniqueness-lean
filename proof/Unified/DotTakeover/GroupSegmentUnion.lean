import Unified.DotTakeover.GroupSegmentGeometry
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real

/- The input is the single, normalized, deterministic-window bound on
   each actual history event. No dyadic maximum occurs in that input. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local17.Physical (FM focus moment focus_probe centered moment_meas)
variable {Ω : Type*} {Y : Paths.Process Ω} {k c p K C D s δ x : ℝ} {J i l : ℕ}

variable [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {Q : Measure Ω}
    {A : ℝ≥0 → Ω → ℝ}

def Shift (Q : Measure Ω) (F : Filtration ℝ≥0 m) (Y : Paths.Process Ω)
    (A : ℝ≥0 → Ω → ℝ) (k c p K C : ℝ) : Prop :=
  ∀ (r : ℝ≥0) (s δ D : ℝ), 0 < s → δ ∈ Ioc (0:ℝ) 1 → (r:ℝ) + s*δ ≤ 2 →
    D ∈ Icc (31+δ) 34 → ∀ x : ℝ, 1 ≤ x → ∀ G, MeasurableSet[F r] G →
    Q.real ({w | x * δ^c * (1 + (A (along r s δ) w - A r w))^K <
      swing (fun q => zoomB Y k r s D q w) 0 δ / (1 + zoomB Y k r s D 0 w)} ∩ G)
      ≤ C * x^(-p) * δ^p * Q.real G

def Δ (A : ℝ≥0 → Ω → ℝ) (J l : ℕ) (w : Ω) :=
  A (v J (l-1)) w - A (v J l) w

def numerator (Y : Paths.Process Ω) (k : ℝ) (J l i : ℕ) (w : Ω) :=
  swing (fun t => B Y k J i t w) (v J l) (v J (l-1))

def score (Y : Paths.Process Ω) (A : ℝ≥0 → Ω → ℝ) (k c K : ℝ)
    (J l i : ℕ) (w : Ω) : ℝ :=
  numerator Y k J l i w /
    ((1+B Y k J i (v J l) w) * frac i l ^ c * (1+Δ A J l w)^K)

def factor (Y : Paths.Process Ω) (A : ℝ≥0 → Ω → ℝ) (k c K : ℝ)
    (J l : ℕ) (w : Ω) : ℝ :=
  max 1 (((Finset.Ico 1 l).sup (fun i => (score Y A k c K J l i w).toNNReal) : ℝ≥0) : ℝ)

def unitCost (C p : ℝ) := C * (1 - (1/2:ℝ)^p)⁻¹

omit m in
theorem one_le (w : Ω) : 1 ≤ factor Y A k c K J l w := le_max_left ..

omit m in
theorem factor_first (w : Ω) : factor Y A k c K J 1 w = 1 := by simp [factor]

omit m in
theorem factor_lt_iff (hx : 1 ≤ x) (w : Ω) :
    x < factor Y A k c K J l w ↔ ∃ i ∈ Finset.Ico 1 l, x < score Y A k c K J l i w := by
  have hn := zero_le_one.trans hx
  rw [factor,lt_max_iff,or_iff_right hx.not_gt]
  conv_lhs => lhs; rw [← Real.coe_toNNReal x hn]
  rw [NNReal.coe_lt_coe,Finset.lt_sup_iff]
  constructor
  · rintro ⟨i,hi,e⟩
    have hu : 0 < (score Y A k c K J l i w).toNNReal := bot_le.trans_lt e
    have h' := NNReal.coe_lt_coe.mpr e
    rw [Real.coe_toNNReal _ hn,Real.coe_toNNReal _ (Real.toNNReal_pos.mp hu).le] at h'
    exact ⟨i,hi,h'⟩
  rintro ⟨i,hi,e⟩
  exact ⟨i,hi,NNReal.coe_lt_coe.mp (by
    rw [Real.coe_toNNReal _ hn,Real.coe_toNNReal _ (hn.trans e.le)]
    exact e)⟩

omit m in
theorem positive_div {a b d y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hy : 0 < y)
    (h : y < a / (b*d)) : y*d < a / b := by
  have hd : 0 < d := by
    by_contra! hn
    exact (hy.trans h).not_ge (div_nonpos_of_nonneg_of_nonpos ha (mul_nonpos_of_nonneg_of_nonpos hb.le hn))
  rw [lt_div_iff₀ hb]
  exact (show y*d*b = y*(b*d) by ring).trans_lt ((lt_div_iff₀ (mul_pos hb hd)).mp h)

theorem score_tail (hs : Shift Q F Y A k c p K C) (hi : i < l) (hj : l ≤ J)
    (hx : 1 ≤ x) {G : Set Ω} (hG : MeasurableSet[F (v J l)] G) [IsFiniteMeasure Q] :
    Q.real ({w | x < score Y A k c K J l i w} ∩ G) ≤
      C * x^(-p) * frac i l ^ p * Q.real G := by
  have he : (v J l : ℝ) + scale i * frac i l ≤ 2 := by
    rw [frac_mul hi.le,← step_len (by omega : 1 ≤ l) hj]
    exact (v_le (show l-1 ≤ J by omega)).trans (by norm_num)
  refine (measureReal_mono ?_).trans
    (hs _ _ _ _ (scale_pos i) (frac_mem i l) he (horizon_mem i l) x hx G hG)
  rintro w ⟨hw,hw'⟩
  refine ⟨?_,hw'⟩
  change x * frac i l ^ c * (1+(A (along (v J l) (scale i) (frac i l)) w-A (v J l) w))^K <
    swing (fun q => zoomB Y k (v J l) (scale i) (horizon i l) q w) 0 (frac i l) /
      (1+zoomB Y k (v J l) (scale i) (horizon i l) 0 w)
  rw [finish hi hj,swing_zoom hi hj,zoomB_eq hi hj
    (left_mem_Icc.mpr (frac_mem i l).1.le),along_zero,mul_assoc]
  have hp : 0 < 1+B Y k J i (v J l) w := add_pos_of_pos_of_nonneg zero_lt_one (B_nonneg ..)
  have hu : 0 ≤ numerator Y k J l i w := by
    apply Real.sSup_nonneg
    rintro _ ⟨_,_,rfl⟩
    exact abs_nonneg _
  change x < numerator Y k J l i w /
    ((1+B Y k J i (v J l) w) * frac i l ^ c * (1+Δ A J l w)^K) at hw
  rw [mul_assoc] at hw
  exact positive_div hu hp (zero_lt_one.trans_le hx) hw

theorem geometric (hp : 0 < p) (l : ℕ) :
    ∑ i ∈ Finset.Ico 1 l, frac i l ^ p ≤ (1 - (1/2:ℝ)^p)⁻¹ := by
  let z : ℝ := (1/2:ℝ)^p
  have hz : 0 ≤ z := by unfold z; positivity
  have ht : z < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  have he (i : ℕ) : frac i l ^ p = z^(l-i) := by
    unfold frac scale z
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/2:ℝ)),mul_comm (↑(l-i):ℝ),
      Real.rpow_mul_natCast (by norm_num : 0 ≤ (1/2:ℝ))]
  let I := Finset.Ico 1 l
  have hinj : Set.InjOn (fun i => l-i) (I : Set ℕ) := by
    intro a ha b hb e
    obtain ⟨_,ha⟩ := Finset.mem_Ico.mp (show a ∈ Finset.Ico 1 l from ha)
    obtain ⟨_,hb⟩ := Finset.mem_Ico.mp (show b ∈ Finset.Ico 1 l from hb)
    dsimp at e
    omega
  simp_rw [he]
  have h := (summable_geometric_of_lt_one hz ht).sum_le_tsum (I.image (fun i => l-i))
    (fun n _ => pow_nonneg hz n)
  rw [Finset.sum_image hinj,tsum_geometric_of_lt_one hz ht] at h
  exact h

theorem factor_event [IsFiniteMeasure Q] (hs : Shift Q F Y A k c p K C)
    (hp : 0 < p) (hc : 0 ≤ C) (hj : l ≤ J) (hx : 1 ≤ x)
    {G : Set Ω} (hG : MeasurableSet[F (v J l)] G) :
    Q.real ({w | x < factor Y A k c K J l w} ∩ G) ≤
      unitCost C p * x^(-p) * Q.real G := by
  let I := Finset.Ico 1 l
  let f := fun i => {w | x < score Y A k c K J l i w} ∩ G
  have eq : ({w | x < factor Y A k c K J l w} ∩ G) = ⋃ i ∈ I, f i := by
    ext w
    constructor
    · rintro ⟨hw,hg⟩
      obtain ⟨i,hi,e⟩ := (factor_lt_iff hx w).mp hw
      exact mem_iUnion₂.mpr ⟨i,hi,e,hg⟩
    intro hw
    obtain ⟨i,hi,e,hg⟩ := mem_iUnion₂.mp hw
    exact ⟨(factor_lt_iff hx w).mpr ⟨i,hi,e⟩,hg⟩
  rw [eq]
  refine (measureReal_biUnion_finset_le I f).trans ?_
  refine (Finset.sum_le_sum (fun i hi => score_tail hs (Finset.mem_Ico.mp hi).2 hj hx hG)).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have hx0 := zero_lt_one.trans_le hx
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (geometric hp l)
    (by positivity : 0 ≤ C*x^(-p))) measureReal_nonneg).trans_eq (by unfold unitCost; ring)

end Unified.DotTakeover.Segment
#print axioms Unified.DotTakeover.Segment.factor_event
