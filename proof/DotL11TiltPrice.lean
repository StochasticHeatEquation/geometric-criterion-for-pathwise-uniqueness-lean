import DotL11TiltRate

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt

def readPrice (r : Regularization α) (γ K e R : ℝ) (t : ℝ → ℝ≥0)
    (a : Paths.Field Ω) (τ : Ω → ℝ≥0) (s : ℝ) (ω : Ω) :=
  if t s ≤ τ ω then
    ∫ y, drift r.D r.ξ α γ K e R s (fun x => (a (t s) ω x : ℝ)) y
  else 0

def price (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0) (a : Paths.Field Ω) (n : ℕ) :=
  readPrice r γ K e R (clock ((T:ℝ)+δ)) a (cut a T n)

omit m in
theorem rate_price (s : ℝ) (ω : Ω) (n : ℕ) :
    stoppedRate r γ K e R δ T X a (cut a T n) s ω =
      stoppedValue K e R δ T X (cut a T n) s ω * price r γ K e R δ T a n s ω := by
  unfold stoppedRate price readPrice clock
  dsimp only
  split <;> simp

theorem price_meas {t : ℝ → ℝ≥0} {τ : Ω → ℝ≥0}
    (ht : Measurable t) (hτ : Measurable τ)
    (mu : Measurable (fun p : (ℝ × Ω) × ℝ => (a (t p.1.1) p.1.2 p.2 : ℝ))) :
    Measurable (Function.uncurry (readPrice r γ K e R t a τ)) := by
  let u (q : ℝ × Ω) (x : ℝ) := (a (t q.1) q.2 x : ℝ)
  have mv : Measurable (fun p : (ℝ × Ω) × ℝ => V K e R p.1.1 p.2) := by
    unfold V square
    fun_prop
  have ms : Measurable (side R) :=
    measurable_const.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
  have mh : Measurable (fun p : (ℝ × Ω) × ℝ => heat K e R p.1.1 p.2) := by
    unfold heat square
    fun_prop
  have ma : Measurable (fun p : (ℝ × Ω) × ℝ => active r.D r.ξ γ p.2 (u p.1 p.2)) := by
    have ha : MeasurableSet ((fun p : (ℝ × Ω) × ℝ => p.2) ⁻¹' r.D) :=
      measurable_snd r.interval.measurableSet
    have eq : (fun p : (ℝ × Ω) × ℝ => active r.D r.ξ γ p.2 (u p.1 p.2)) =
        (Prod.snd ⁻¹' r.D).indicator
          (fun p => (max (u p.1 p.2) 0 + r.ξ)^γ - r.ξ^γ) := by
      ext p
      by_cases h : p.2 ∈ r.D <;> simp [active,h]
    rw [eq]
    exact Measurable.indicator (by fun_prop) ha
  have mz : Measurable (fun p : ℝ × Ω =>
      ∫ y, drift r.D r.ξ α γ K e R p.1 (u p) y) :=
    (((mu.mul mh).add ((ma.pow_const α).mul (mv.pow_const α))).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  exact Measurable.ite (measurableSet_le (ht.comp measurable_fst) (hτ.comp measurable_snd))
    mz measurable_const

theorem price_actual (hp : Paths.PredictableField F.predictable a) (T : ℝ≥0) (n : ℕ) :
    Measurable (Function.uncurry (price r γ K e R δ T a n)) :=
  price_meas (t:=clock ((T:ℝ)+δ)) (by unfold clock; fun_prop) (cut_meas hp T n)
    (density_meas hp T δ)

omit [F.IsRightContinuous] in
theorem min_read {τ : Ω → ℝ≥0}
    (h : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    Measurable[F t] (fun ω => min (τ ω) t) := by
  apply measurable_of_Iic
  intro u
  by_cases hu : t ≤ u
  · have he : (fun ω => min (τ ω) t) ⁻¹' Iic u = univ := by
      ext ω
      exact iff_true_intro ((min_le_right ..).trans hu)
    rw [he]
    exact MeasurableSet.univ
  have he : (fun ω => min (τ ω) t) ⁻¹' Iic u =
      {ω | (τ ω : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_preimage,mem_Iic,min_le_iff,hu,or_false,mem_ofPred_eq,WithTop.coe_le_coe]
  rw [he]
  exact F.mono (le_of_not_ge hu) _ (h u)

private theorem read_past (p f : ℝ → Ω → ℝ) (b s : ℝ)
    (he : ∀ v : ℝ, s ≤ v → p v = f v)
    (hm : Measurable (Function.uncurry f)) :
    Measurable (p s) ∧ Measurable (primitive b p s) := by
  constructor
  · rw [he s le_rfl]
    exact hm.comp (measurable_prodMk_left (x:=s))
  have hr : primitive b p s = fun ω => ∫ v in Ioc s b, f v ω := by
    funext ω
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [he v hv.1.le]
  rw [hr]
  exact (hm.stronglyMeasurable.integral_prod_left' (μ:=(volume : Measure ℝ).restrict (Ioc s b))).measurable

theorem price_past (hp : Paths.PredictableField F.predictable a) (T : ℝ≥0) (n : ℕ) (s : ℝ) :
    Measurable[F (clock ((T:ℝ)+δ) s)] (price r γ K e R δ T a n s) ∧
    Measurable[F (clock ((T:ℝ)+δ) s)]
      (primitive ((T:ℝ)+δ) (price r γ K e R δ T a n) s) := by
  let b := (T:ℝ)+δ
  let t := clock b s
  let c (v : ℝ) : Iic t := ⟨min (clock b v) t,min_le_right (clock b v) t⟩
  let τ := fun ω => min (cut a T n ω) t
  let f := readPrice r γ K e R (fun v => (c v).val) a τ
  have he (v : ℝ) (hv : s ≤ v) : price r γ K e R δ T a n v = f v := by
    have hv' : clock b v ≤ t := Real.toNNReal_mono (sub_le_sub_left hv b)
    funext ω
    change readPrice r γ K e R (clock b) a (cut a T n) v ω = _
    simp only [f,readPrice,c,τ,min_eq_left hv',le_min_iff,hv',and_true]
  have hτ : Measurable[F t] τ := min_read (cut_stop hp T n) t
  let : MeasurableSpace Ω := F t
  have hc : Measurable c :=
    ((show Measurable (clock b) by unfold clock; fun_prop).min measurable_const).subtype_mk
  have ht : @Measurable ((ℝ × Ω) × ℝ) (ℝ≥0 × Ω) _ F.predictable
      (fun p => ((c p.1.1).val,p.1.2)) :=
    (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      ((hc.comp measurable_fst.fst).prodMk measurable_fst.snd)
  have hm : Measurable (Function.uncurry f) :=
    price_meas (measurable_subtypeVal.comp hc) hτ
      (NNReal.continuous_coe.measurable.comp (hp.comp (ht.prodMk measurable_snd)))
  exact read_past (price r γ K e R δ T a n) f b s he hm

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
