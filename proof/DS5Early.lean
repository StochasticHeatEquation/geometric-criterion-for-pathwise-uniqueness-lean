import DS5Moments
import Mathlib.Probability.ConditionalExpectation

/-! Exact conditional probability of a mark in the full normalized box.
    This gives a uniform bound for the event that a mark arrived earlier
    than the space-time location being sampled. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Stable
open scoped NNReal ENNReal
namespace DS5.Moments
open DS5.Marks
set_option maxHeartbeats 1400000

def timeBox : Set ℝ≥0 := NNReal.toReal ⁻¹' Icc (1/4:ℝ) (1/2)
def spaceBox := Icc (-(1/4):ℝ) (1/4)

theorem time_mass : ((volume : Measure ℝ).comap NNReal.toReal) timeBox =
    volume (Icc (1/4:ℝ) (1/2)) := by
  have emb := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hi : Icc (1/4:ℝ) (1/2) ⊆ range NNReal.toReal := by
    rw [NNReal.range_coe]
    exact fun _ h => le_trans (by norm_num : (0:ℝ) ≤ 1/4) h.1
  rw [Measure.comap_apply _ emb.injective (fun _ h => emb.measurableSet_image' h) _
    (show MeasurableSet timeBox from emb.measurable measurableSet_Icc),timeBox,
    image_preimage_eq_of_subset hi]

def markBox (a : Index) (ε : ℝ) : Window a where
  carrier := timeBox ×ˢ spaceBox ×ˢ DS5.Marks.band ε
  measurable := (measurable_coe_nnreal_real measurableSet_Icc).prod
    (measurableSet_Icc.prod measurableSet_Icc)
  finite := by
    rw [intensity_rectangle,time_mass]
    exact ENNReal.mul_ne_top (measure_Icc_lt_top.ne)
      (ENNReal.mul_ne_top (measure_Icc_lt_top.ne) (band_finite a ε))

theorem mark_rate (a : Index) (ε : ℝ) :
    (intensity a).real (markBox a ε).carrier = (marks a).real (DS5.Marks.band ε) / 8 := by
  change (intensity a).real (timeBox ×ˢ spaceBox ×ˢ DS5.Marks.band ε) = _
  rw [measureReal_def,intensity_rectangle,time_mass,ENNReal.toReal_mul,ENNReal.toReal_mul]
  change volume.real (Icc (1/4:ℝ) (1/2)) *
    (volume.real (Icc (-(1/4):ℝ) (1/4)) * (marks a).real (DS5.Marks.band ε)) = _
  rw [Real.volume_real_Icc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2),
    Real.volume_real_Icc_of_le (by norm_num : (-(1/4):ℝ) ≤ 1/4)]
  ring

theorem small_band (a : Index) {R d : ℝ} (hd : 0 < d) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, R * (intensity a).real (markBox a ε).carrier ≤ d := by
  let f := fun x : ℝ => R * ((coefficient a / a.val * (1-(1+x)^(-a.val))) / 8)
  have hf : ContinuousAt f 0 := by
    have h : ContinuousAt (fun x : ℝ => (1+x)^(-a.val)) 0 :=
      (show ContinuousAt (fun x : ℝ => 1+x) 0 from continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
    exact continuousAt_const.mul ((continuousAt_const.mul
      (continuousAt_const.sub h)).div_const _)
  have h0 : f 0 = 0 := by simp [f]
  have ev : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < d :=
    (hf.continuousWithinAt.tendsto).eventually (gt_mem_nhds (h0.trans_lt hd))
  filter_upwards [ev,self_mem_nhdsWithin] with x h hx
  have hpos : 0 < x := hx
  rw [mark_rate,DS5.Marks.band,band_formula a (by linarith : (1:ℝ) ≤ 1+x)]
  exact h.le

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)

def hit (ε : ℝ) : Set Ω := {ω | D.N ω (markBox a ε).carrier ≠ 0}

theorem hit_meas (ε : ℝ) : MeasurableSet (hit D ε) :=
  (D.eval _ (markBox a ε).measurable) (measurableSet_singleton 0).compl

theorem hit_cond (ε : ℝ) :
    P[flag (hit D ε) | F 0] =ᵐ[P]
      fun _ => 1 - exp (-((marks a).real (DS5.Marks.band ε) / 8)) := by
  let A := markBox a ε
  let B := {ω | D.count A ω = 0}
  have future : ∀ p ∈ A.carrier, 0 < p.1 := by
    intro p hp
    exact NNReal.coe_lt_coe.mp (lt_of_lt_of_le (by norm_num : ((0:ℝ≥0):ℝ) < 1/4) hp.1.1)
  have hm : futureCounts D.count 0 ≤ m := iSup_le fun i => (D.measurable i.val).comap_le
  have hb : MeasurableSet[futureCounts D.count 0] B :=
    (le_iSup (fun i : {X : Window a // ∀ p ∈ X.carrier, 0 < p.1} =>
      MeasurableSpace.comap (D.count i.val) inferInstance) ⟨A,future⟩)
      B ⟨{0},measurableSet_singleton 0,rfl⟩
  have he : flag (hit D ε) =ᵐ[P] flag Bᶜ := by
    filter_upwards [D.version A] with ω h
    have e : ω ∈ hit D ε ↔ ω ∈ Bᶜ := by
      change D.N ω A.carrier ≠ 0 ↔ ¬ D.count A ω = 0
      simp only [h,ne_eq,Nat.cast_eq_zero]
    by_cases k : ω ∈ hit D ε
    · rw [flag,flag,indicator_of_mem k,indicator_of_mem (e.mp k)]
    · rw [flag,flag,indicator_of_notMem k,indicator_of_notMem (mt e.mpr k)]
  have hsm : StronglyMeasurable[futureCounts D.count 0] (flag Bᶜ) :=
    stronglyMeasurable_const.indicator hb.compl
  refine (condExp_congr_ae he).trans ((condExp_indep_eq hm (F.le 0) hsm
    (D.future 0).symm).trans ?_)
  have hmass : P.real B = exp (-((marks a).real (DS5.Marks.band ε) / 8)) := by
    unfold B
    rw [measureReal_def,D.void_probability A,ENNReal.toReal_ofReal (exp_pos _).le]
    rw [show (intensity a).real A.carrier = (marks a).real (DS5.Marks.band ε) / 8 from mark_rate a ε]
  filter_upwards with ω
  change (∫ x, flag Bᶜ x ∂P) = _
  rw [flag,integral_indicator (hm B hb).compl,setIntegral_const,smul_eq_mul,mul_one,
    probReal_compl_eq_one_sub (hm B hb),hmass]

/-- Any earlier-hit event included in the box event enjoys this bound.
    No independence from the field U is used. -/
theorem earlier_bound {B : Set Ω} (mb : MeasurableSet B) {ε R d : ℝ} (hr : 0 ≤ R)
    (hs : R * (intensity a).real (markBox a ε).carrier ≤ d)
    (inc : ∀ᵐ ω ∂P, ω ∈ B → ω ∈ hit D ε) :
    ∀ᵐ ω ∂P, R * P[flag B | F 0] ω ≤ d := by
  have ib : Integrable (flag B) P := (integrable_const _).indicator mb
  have ih : Integrable (flag (hit D ε)) P := (integrable_const _).indicator (hit_meas D ε)
  have ord : flag B ≤ᵐ[P] flag (hit D ε) := by
    filter_upwards [inc] with x hx
    by_cases h : x ∈ B
    · simp [flag,h,hx h]
    · by_cases g : x ∈ hit D ε <;> simp [flag,h,g]
  filter_upwards [condExp_mono (m:=F 0) ib ih ord,hit_cond D ε] with ω h e
  rw [e] at h
  rw [mark_rate] at hs
  exact (mul_le_mul_of_nonneg_left (h.trans
    (by linarith [add_one_le_exp (-((marks a).real (DS5.Marks.band ε) / 8))])) hr).trans hs

#print axioms time_mass
#print axioms mark_rate
#print axioms small_band
#print axioms hit_cond
#print axioms earlier_bound
end DS5.Moments
