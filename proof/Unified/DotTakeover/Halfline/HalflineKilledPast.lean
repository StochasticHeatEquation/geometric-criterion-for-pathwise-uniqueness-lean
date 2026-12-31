import Unified.DotTakeover.Halfline.HalflineKilledIter
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven ProbabilityTheory
variable {H : Set ℝ} {d : ℝ} (p : Scheme) (μ : FiniteMeasure ℝ)
def earlierH (H : Set ℝ) (t : ℝ) := earlier t ∩ {z : Point | z.2.1 ∈ H}
theorem earlierH_meas (mh : MeasurableSet H) (t : ℝ) : MeasurableSet (earlierH H t) :=
  (earlier_meas t).inter (measurable_fst.comp measurable_snd mh)
theorem earlierH_mono {s t : ℝ} (hst : s ≤ t) : earlierH H s ⊆ earlierH H t :=
  fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans_le hst⟩,hz.2⟩
theorem marked_seed_past (mh : MeasurableSet H) {M M' : Tape} {u v : Driven.Profile} {t r : ℝ}
    (hm : (M : Measure Point).restrict (earlierH H t) = (M' : Measure Point).restrict (earlierH H t))
    (he : ∀ᵐ z ∂(M : Measure Point), z ∈ earlierH H t → u z.1 z.2.1 = v z.1 z.2.1)
    (hrt : r ≤ t) (x : ℝ) :
    markedSeed H d p μ M u (r,x) = markedSeed H d p μ M' v (r,x) := by
  have hs := earlierH_mono (H:=H) hrt
  have hm' := congrArg (fun ν : Measure Point => ν.restrict (earlierH H r)) hm
  simp only [Measure.restrict_restrict_of_subset hs] at hm'
  let f (v : Driven.Profile) (a : Point) :=
    Real.exp (-p.C*(r-a.1))*killed H d (r-a.1) x a.2.1 *
      (Ioi (0:ℝ≥0)).indicator (fun _ => strength p v a) a.1
  have hf (v : Driven.Profile) (a : Point) :
    (earlierH H r).indicator (f v) a = f v a := by
    by_cases ht : a ∈ earlierH H r
    · exact indicator_of_mem ht _
    rw [indicator_of_notMem ht]
    symm
    by_cases h1 : 0 < a.1
    · by_cases h2 : (a.1:ℝ) < r
      · have hx : a.2.1 ∉ H := fun h => ht ⟨⟨h1,h2⟩,h⟩
        simp [f,killed,hx]
      · simp [f,killed,heatKernel,h2]
    · simp [f,h1]
  have eq (ν : Measure Point) (v : Driven.Profile) :
    (∫ a, f v a ∂ν) = ∫ a in earlierH H r, f v a ∂ν := by
    rw [← integral_indicator (earlierH_meas mh r)]
    exact integral_congr_ae (ae_of_all _ fun a => (hf v a).symm)
  change start H d p.C μ (r,x) + (∫ a, f u a ∂(M : Measure Point)) =
    start H d p.C μ (r,x) + (∫ a, f v a ∂(M' : Measure Point))
  rw [eq (M : Measure Point) u,eq (M' : Measure Point) v,← hm']
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (earlierH_meas mh r)] with z hz hz'
  simp only [f,strength,hz (hs hz')]

theorem kernel_past (mh : MeasurableSet H) (C t x : ℝ) :
    ∀ᵐ q ∂kernel (weight H d C) (t,x), q.1 ∈ Ioo 0 t := by
  rw [kernel,ae_withDensity_iff]
  · filter_upwards with q
    by_cases h : q.1 ∈ Ioo 0 t
    · simp [h]
    · have h' : ¬(0 < q.1 ∧ q.1 < t) := h
      simp [weight,h']
  · exact (weight_meas mh d C).comp (measurable_const.prodMk measurable_id)

theorem killed_iter_past (mh : MeasurableSet H) {M M' : Tape} {t : ℝ}
    (hm : (M : Measure Point).restrict (earlierH H t) = (M' : Measure Point).restrict (earlierH H t))
    (n : ℕ) : ∀ r, 0 < r → r ≤ t → ∀ x, killedIter H d p μ n M r x = killedIter H d p μ n M' r x := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih =>
    intro r hr hrt x
    simp only [killedIter,step]
    rw [marked_seed_past p μ mh hm (ae_of_all _ fun z hz =>
      ih _ (NNReal.coe_pos.mpr hz.1.1) hz.1.2.le _) hrt x]
    congr 1
    apply integral_congr_ae
    filter_upwards [kernel_past (d:=d) mh p.C r x] with q hq
    rw [Function.uncurry,Function.uncurry,ih _ hq.1 (hq.2.le.trans hrt) _]

theorem killed_field_past (mh : MeasurableSet H) {M M' : Tape} {t : ℝ}
    (hm : (M : Measure Point).restrict (earlierH H t) = (M' : Measure Point).restrict (earlierH H t))
    (ht : 0 < t) (x : ℝ) : killedField H d p μ M t x = killedField H d p μ M' t x := by
  unfold killedField
  congr 1
  funext n
  exact killed_iter_past p μ mh hm n t ht le_rfl x

open SHEClosed.Actual.Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Layer α k)
def killedGenerated : Paths.Field Ω :=
  fun t ω x => (killedField H d p μ (history k (observed D L ω) t) t x).toNNReal

theorem killed_generated_pred [F.IsComplete P] (mh : MeasurableSet H) :
    Paths.PredictableField F.predictable (killedGenerated (H:=H) (d:=d) p μ D L) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let g := fun z : (ℝ≥0 × Ω) × ℝ => (history k (observed D L z.1.2) z.1.1,(z.1.1:ℝ),z.2)
  have hm : Measurable g :=
    (((history_pred D L).comp measurable_fst).prodMk
      ((NNReal.continuous_coe.measurable.comp ((Picard.predictable_time (F:=F)).comp
        measurable_fst)).prodMk measurable_snd))
  exact measurable_real_toNNReal.comp ((killed_field_meas H d p μ mh).comp (f:=g) hm)

#print axioms killed_field_past
#print axioms killed_generated_pred
end SHEClosed.Actual.Takeover.Halfline
