import L14Increment.IntervalPast

/-! Past-event averages on the original filtration determine event integrals
for its usual augmentation. Representatives may depend on the two intervals. -/

noncomputable section
open Filter Set MeasureTheory SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology
namespace SHEUnified.L14Increment

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {G : Filtration ℝ≥0 m} {r C : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {s t : ℝ≥0} {A : Set Ω}

namespace IntervalPast

def reading (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (A : Set Ω) (u : ℝ) : ℝ :=
  ∫ ω in A, W u.toNNReal ω ∂P

/-- The premise uses only the original past and strictly interior windows. -/
def RawMeans (P : Measure Ω) (G : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ) (r : ℝ) : Prop :=
  ∀ (u : ℝ≥0), (u : ℝ) < r → ∀ B : Set Ω, MeasurableSet[G u] B →
    ∀ a b c d : ℝ, (u : ℝ) < a → a < b → b < r → (u : ℝ) < c → c < d → d < r →
      mean (reading P W B) a b = mean (reading P W B) c d

theorem mean_eq_interval (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    mean f a b = (∫ t in a..b, f t) / (b - a) := by
  rw [mean, intervalIntegral.integral_of_le hab.le,
    setIntegral_congr_set (f := f) (μ := volume) (Ioo_ae_eq_Ioc (a := a) (b := b))]

theorem rawMeans_of_interval
    (h : ∀ (u : ℝ≥0), (u : ℝ) < r → ∀ B : Set Ω, MeasurableSet[G u] B →
      ∀ a b c d : ℝ, (u : ℝ) < a → a < b → b < r → (u : ℝ) < c → c < d → d < r →
        (∫ z in a..b, ∫ ω in B, W z.toNNReal ω ∂P) / (b - a) =
        (∫ z in c..d, ∫ ω in B, W z.toNNReal ω ∂P) / (d - c)) :
    RawMeans P G W r := by
  intro u hu B hB a b c d ha hab hb hc hcd hd
  rw [mean_eq_interval _ hab, mean_eq_interval _ hcd]
  exact h u hu B hB a b c d ha hab hb hc hcd hd

/-- No global choice of an event in the raw past at the cut is required. -/
theorem transfer (h : RawMeans P G W r)
    (rep : ∀ u : ℝ≥0, s < u → (u : ℝ) < r → ∃ B, MeasurableSet[G u] B ∧ A =ᵐ[P] B)
    (a b c d : ℝ) (ha : (s : ℝ) < a) (hab : a < b) (hb : b < r)
    (hc : (s : ℝ) < c) (hcd : c < d) (hd : d < r) :
    mean (reading P W A) a b = mean (reading P W A) c d := by
  obtain ⟨z, hsz, hz⟩ := exists_between (lt_min ha hc)
  let u : ℝ≥0 := ⟨z, s.coe_nonneg.trans hsz.le⟩
  have hua : (u : ℝ) < a := hz.trans_le (min_le_left _ _)
  have huc : (u : ℝ) < c := hz.trans_le (min_le_right _ _)
  have hur := (hua.trans hab).trans hb
  obtain ⟨B, hB, eq⟩ := rep u (NNReal.coe_lt_coe.mp hsz) hur
  have e : reading P W A = reading P W B := by
    funext v
    exact setIntegral_congr_set (f := W v.toNNReal) eq
  rw [e]
  exact h u hur B hB a b c d hua hab hb huc hcd hd

theorem usual_rep [P.IsComplete] (hA : MeasurableSet[usual P G s] A)
    (u : ℝ≥0) (hu : s < u) : ∃ B, MeasurableSet[G u] B ∧ A =ᵐ[P] B := by
  have le : usual P G s ≤ aug P (G u) := by
    unfold usual
    rw [Filtration.rightCont_eq]
    exact iInf_le_of_le u (iInf_le_of_le hu le_rfl)
  exact le A hA

variable [IsFiniteMeasure P]

/-- The exceptional set for a bound or a right limit may depend on the time.
We never require one exceptional set for uncountably many inequalities. -/
theorem reading_right
    (hmeas : ∀ t : ℝ≥0, (t : ℝ) < r → AEStronglyMeasurable (W t) P)
    (hb : ∀ t : ℝ≥0, (t : ℝ) < r → ∀ᵐ ω ∂P, ‖W t ω‖ ≤ C)
    (hrc : ∀ t : ℝ≥0, (t : ℝ) < r → ∀ᵐ ω ∂P,
      ContinuousWithinAt (fun v => W v ω) (Ioi t) t)
    (A : Set Ω) {u : ℝ} (hu : 0 ≤ u) (hur : u < r) :
    ContinuousWithinAt (reading P W A) (Ioi u) u := by
  have hv : ∀ᶠ v : ℝ in 𝓝[>] u, (v.toNNReal : ℝ) < r := by
    filter_upwards [Ioo_mem_nhdsGT hur] with v hv
    rw [Real.coe_toNNReal v (hu.trans hv.1.le)]
    exact hv.2
  have ht : Tendsto Real.toNNReal (𝓝[>] u) (𝓝[>] u.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto u).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hur] with v hv
    rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu,
      Real.coe_toNNReal _ (hu.trans hv.1.le)]
    exact hv.1
  apply tendsto_integral_filter_of_dominated_convergence
    (μ := P.restrict A) (F := fun v : ℝ => W v.toNNReal)
    (f := W u.toNNReal) (l := 𝓝[>] u) (fun _ => C)
  · exact hv.mono fun _ h => (hmeas _ h).restrict
  · exact hv.mono fun _ h => ae_restrict_of_ae (hb _ h)
  · exact integrable_const _
  · apply ae_restrict_of_ae
    filter_upwards [hrc u.toNNReal (by rwa [Real.coe_toNNReal _ hu])] with ω hω
    exact hω.tendsto.comp ht

/-- General finite-measure version. The only property of the event needed
is representability in the completed raw past at each strictly later cut. -/
theorem recover
    (hmeas : ∀ t : ℝ≥0, (t : ℝ) < r → AEStronglyMeasurable (W t) P)
    (hb : ∀ t : ℝ≥0, (t : ℝ) < r → ∀ᵐ ω ∂P, ‖W t ω‖ ≤ C)
    (hrc : ∀ t : ℝ≥0, (t : ℝ) < r → ∀ᵐ ω ∂P,
      ContinuousWithinAt (fun v => W v ω) (Ioi t) t)
    (h : RawMeans P G W r) (hst : s ≤ t) (htr : (t : ℝ) < r)
    (rep : ∀ u : ℝ≥0, s < u → (u : ℝ) < r → ∃ B, MeasurableSet[G u] B ∧ A =ᵐ[P] B) :
    ∫ ω in A, W s ω ∂P = ∫ ω in A, W t ω ∂P := by
  have h₁ (v : ℝ) (hv : v ∈ Ico (s : ℝ) r) :=
    reading_right hmeas hb hrc A (s.coe_nonneg.trans hv.1) hv.2
  have h₂ (v : ℝ) (hv : v ∈ Ico (s : ℝ) r) :
      ‖reading P W A v‖ ≤ C * (P.restrict A).real univ := by
    have hr : (v.toNNReal : ℝ) < r := by
      rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hv.1)]
      exact hv.2
    exact norm_integral_le_of_norm_le_const (μ := P.restrict A) (f := W v.toNNReal)
      (ae_restrict_of_ae (hb _ hr))
  have st := NNReal.coe_le_coe.mpr hst
  have e := eq_of_means h₁ h₂ (transfer h rep) (u := (s : ℝ)) (v := (t : ℝ))
    ⟨le_rfl, st.trans_lt htr⟩ ⟨st, htr⟩
  simpa only [reading, Real.toNNReal_coe] using e

end IntervalPast

open IntervalPast

/-- D. Past-event equalities on pairs of open intervals imply the pointwise
martingale identity for the usual augmentation on the same probability space. -/
theorem usual_event_of_interval_averages [IsProbabilityMeasure P] [P.IsComplete]
    (hmeas : ∀ t : ℝ≥0, (t : ℝ) < r → Measurable (W t))
    (hb : ∀ t : ℝ≥0, (t : ℝ) < r → ∀ᵐ ω ∂P, ‖W t ω‖ ≤ C)
    (hrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) < r →
      ContinuousWithinAt (fun v => W v ω) (Ioi t) t)
    (h : ∀ (u : ℝ≥0), (u : ℝ) < r → ∀ B : Set Ω, MeasurableSet[G u] B →
      ∀ a b c d : ℝ, (u : ℝ) < a → a < b → b < r → (u : ℝ) < c → c < d → d < r →
        (∫ z in Ioo a b, ∫ ω in B, W z.toNNReal ω ∂P) / (b - a) =
        (∫ z in Ioo c d, ∫ ω in B, W z.toNNReal ω ∂P) / (d - c))
    (hst : s ≤ t) (htr : (t : ℝ) < r) (hA : MeasurableSet[usual P G s] A) :
    ∫ ω in A, W s ω ∂P = ∫ ω in A, W t ω ∂P :=
  recover (G := G) (fun v hv => (hmeas v hv).aestronglyMeasurable) hb
    (fun v hv => hrc.mono fun _ hw => hw v hv) h hst htr (fun u hu _ => usual_rep hA u hu)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.IntervalPast.mean_eq_interval
#print axioms SHEUnified.L14Increment.IntervalPast.rawMeans_of_interval
#print axioms SHEUnified.L14Increment.IntervalPast.transfer
#print axioms SHEUnified.L14Increment.IntervalPast.usual_rep
#print axioms SHEUnified.L14Increment.IntervalPast.reading_right
#print axioms SHEUnified.L14Increment.IntervalPast.recover
#print axioms SHEUnified.L14Increment.usual_event_of_interval_averages
