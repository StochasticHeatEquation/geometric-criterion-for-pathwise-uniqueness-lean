import Unified.DotTakeover.EarlyWindowReads

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Finset SheTheorem Unified
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
open SHEUnified.G20Exact.Entropy (Time terminal H)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage chance_int_center real_average_nonneg real_average_le_one)
open ClosedWindow (chance)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

theorem uniform_ordinary_caps {σ C0 u : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C0) (hu : 0 < u)
    (N : ℕ) (R : ℕ → ℕ → FM → ℝ)
    (prob : ∀ n j μ, 0 ≤ R n j μ ∧ R n j μ ≤ 1)
    (ordinary : ∀ j ≤ N, limsup (fun n => ⨆ μ : FM, R n j μ) atTop ≤ C0*(u/(u+dyad j))^σ) :
    ∀ᶠ n in atTop, ∀ j ≤ N, ∀ μ, 0 ≤ R n j μ ∧ R n j μ ≤ (C0+1)*(u/dyad j)^σ := by
  have hj (j : Fin (N+1)) : ∀ᶠ n in atTop, ∀ μ,
      0 ≤ R n j μ ∧ R n j μ ≤ (C0+1)*(u/dyad j)^σ := by
    have hw := dyad_pos j
    have hc : (u/(u+dyad j))^σ ≤ (u/dyad j)^σ := Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hu.le hw (by linarith)) hσ.le
    have hlt : C0*(u/(u+dyad j))^σ < (C0+1)*(u/dyad j)^σ :=
      (mul_le_mul_of_nonneg_left hc hC).trans_lt (mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos (by positivity) _))
    have hbd n : BddAbove (Set.range (R n j)) := ⟨1,by rintro _ ⟨μ,rfl⟩; exact (prob n j μ).2⟩
    have hhi n : (⨆ μ, R n j μ) ≤ 1 := ciSup_le fun μ => (prob n j μ).2
    have hbup : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun n => ⨆ μ, R n j μ) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall hhi)
    have hev := eventually_lt_of_limsup_lt ((ordinary j (Nat.le_of_lt_succ j.isLt)).trans_lt hlt) hbup
    filter_upwards [hev] with n hn
    exact fun μ => ⟨(prob n j μ).1,((le_ciSup (hbd n) μ).trans_lt hn).le⟩
  have h := Filter.eventually_all.mpr hj
  filter_upwards [h] with n hn j hj μ
  exact hn ⟨j,Nat.lt_succ_of_le hj⟩ μ

theorem favorable_meas_state {u k H0 c0 C0 x : ℝ} (hu : 0 < u) (hH : 1 ≤ H0) :
    MeasurableSet {μ : FM | favorable u k H0 c0 C0 x μ} := by
  have hHu : 0 < H0*u := mul_pos (zero_lt_one.trans_le hH) hu
  have m1 := (ClosedWindow.heat_fixed_center (H0*u) x hHu).measurable
  have m2 : Measurable (fun μ : FM => μ.toMeasure.real (Metric.ball x (Real.sqrt u))) :=
    ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp measurable_subtypeVal).ennreal_toReal
  exact (measurableSet_le m1 measurable_const).inter (measurableSet_le measurable_const m2)

/-- Stopped-law comparison, at each fixed deterministic sample time. The
TV error is not multiplied by a number of dyadic levels. -/
theorem favorable_spatial_tv {Ω : Type*} [MeasurableSpace Ω] {Q Qs : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Qs]
    {Y : Ω → FM} (mY : Measurable Y) {u k H0 c0 C0 e : ℝ} (hu : 0 < u) (hH : 1 ≤ H0)
    (hc : 0 < c0) (hC : 0 < C0) (he : 0 ≤ e)
    (tv : ∀ A : Set Ω, MeasurableSet A → Q.real A ≤ Qs.real A+e) :
    let c := c0*heatKernel 1 1
    let C := max (Real.sqrt H0*C0) (c+1)
    (∫ x in sampleCenters, Q.real {w | favorable u k H0 c0 C0 x (Y w)}) ≤
      4*(∫ w, barPsi u k c C (Y w) ∂Qs)+4*e := by
  intro c C
  let L := Qs.toProbabilityMeasure.map Y
  have eq (x : ℝ) : Qs.real {w | narrow u k c C x (Y w)} = (chance u k x (Icc c C) L).toReal := by
    unfold chance L
    rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure]
    have me : MeasurableSet {η : FM | ClosedWindow.read u k (x,η) ∈ Icc c C} :=
      measurableSet_Icc.preimage ((ClosedWindow.read_cont hu k).measurable.comp measurable_prodMk_left)
    rw [Measure.map_apply mY me]
    rfl
  have hInt : Integrable (fun x => (chance u k x (Icc c C) L).toReal) spaceMeasure :=
    chance_int_center hu k c C L
  have h := integral_mono_of_nonneg (μ:=spaceMeasure) (f:=fun x => Q.real {w | favorable u k H0 c0 C0 x (Y w)})
    (ae_of_all _ fun _ => measureReal_nonneg) (hInt.add (integrable_const e)) (ae_of_all _ fun x => by
      change Q.real {w | favorable u k H0 c0 C0 x (Y w)} ≤ (chance u k x (Icc c C) L).toReal+e
      rw [← eq x]
      exact (tv _ ((favorable_meas_state hu hH).preimage mY)).trans
        (add_le_add (measureReal_mono (fun w hw => favorable_window hu hH hc hC (Y w) x hw)) le_rfl))
  simp only [Pi.add_apply] at h
  rw [integral_add hInt (integrable_const e),integral_const,Measure.real,spaceMeasure_mass,ENNReal.toReal_ofNat,smul_eq_mul] at h
  have eq' := barPsi_integral hu k c C L
  unfold ordinaryRealAverage at eq'
  rw [show L.toMeasure = Qs.map Y by rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure],
    integral_map mY.aemeasurable (barPsi_meas hu k c C).aestronglyMeasurable] at eq'
  change (∫ x in sampleCenters, Q.real {w | favorable u k H0 c0 C0 x (Y w)}) ≤
    (∫ x in sampleCenters, (chance u k x (Icc c C) L).toReal)+4*e at h
  change (∫ w, barPsi u k c C (Y w) ∂Qs) = 1/4*(∫ x in sampleCenters, (chance u k x (Icc c C) L).toReal) at eq'
  linarith only [h,eq']

def earlyBracket {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (Y : Time → Ω → FM)
    (h u k H0 c0 C0 : ℝ) (N : ℕ) : ℝ :=
  ∫ t in sampleTimes, ∫ x in sampleCenters,
    Q.real {w | favorable u k H0 c0 C0 x (Y (readTime h u N (N+1) t) w)}

theorem bracket_tv {Ω : Type*} [m : MeasurableSpace Ω] {Q Qs : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Qs] {F : Filtration Time m}
    {Y : Time → Ω → FM} (ad : Adapted F Y)
    (mY : Measurable (Function.uncurry Y)) {h u k H0 c0 C0 e : ℝ}
    (hu : 0 < u) (hH : 1 ≤ H0) (hc : 0 < c0) (hC : 0 < C0) (he : 0 ≤ e)
    (tv : ∀ A : Set Ω, MeasurableSet A → Q.real A ≤ Qs.real A+e) (N : ℕ) :
    let c := c0*heatKernel 1 1
    let C := max (Real.sqrt H0*C0) (c+1)
    earlyBracket Q Y h u k H0 c0 C0 N ≤
      4*(∫ t in sampleTimes, ∫ w, barPsi u k c C (Y (readTime h u N (N+1) t) w) ∂Qs)+e := by
  intro c C
  let g := fun t => ∫ w, barPsi u k c C (Y (readTime h u N (N+1) t) w) ∂Qs
  have mg0 : Measurable (fun p : ℝ × Ω => barPsi u k c C (Y (readTime h u N (N+1) p.1) p.2)) :=
    (barPsi_meas hu k c C).comp (mY.comp (((readTime_meas h u N (N+1)).comp measurable_fst).prodMk measurable_snd))
  have mg : Measurable g := mg0.stronglyMeasurable.integral_prod_right'.measurable
  let Λ := volume.restrict sampleTimes
  letI : IsFiniteMeasure Λ := ⟨by dsimp [Λ,sampleTimes]; rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]; finiteness⟩
  have hg (t : ℝ) : 0 ≤ g t ∧ g t ≤ 1 := by
    have hm := (barPsi_meas hu k c C).comp ((ad (readTime h u N (N+1) t)).mono (F.le _) le_rfl)
    have hi : Integrable (fun w => barPsi u k c C (Y (readTime h u N (N+1) t) w)) Qs :=
      (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg (barPsi_nonneg _ _ _ _ _)]; exact barPsi_le_one _ _ _ _ _)
    exact ⟨integral_nonneg fun _ => barPsi_nonneg _ _ _ _ _,
      (integral_mono hi (integrable_const _) (fun _ => barPsi_le_one _ _ _ _ _)).trans_eq (by rw [integral_const,probReal_univ,one_smul])⟩
  have ig : Integrable g Λ := (integrable_const (1:ℝ)).mono' mg.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hg t).1]; exact (hg t).2)
  have hi := integral_mono_of_nonneg (μ:=Λ)
    (f:=fun t => ∫ x in sampleCenters, Q.real {w | favorable u k H0 c0 C0 x (Y (readTime h u N (N+1) t) w)})
    (ae_of_all _ fun _ => integral_nonneg fun _ => measureReal_nonneg) ((ig.const_mul 4).add (integrable_const (4*e)))
    (ae_of_all _ fun t => favorable_spatial_tv ((ad (readTime h u N (N+1) t)).mono (F.le _) le_rfl) hu hH hc hC he tv)
  simp only [Pi.add_apply] at hi
  rw [integral_add (ig.const_mul 4) (integrable_const (4*e)),integral_const_mul,integral_const,
    Measure.real,show Λ univ = ENNReal.ofReal (1/4:ℝ) by dsimp [Λ,sampleTimes]; rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]; norm_num,
    ENNReal.toReal_ofReal (by norm_num),smul_eq_mul] at hi
  change earlyBracket Q Y h u k H0 c0 C0 N ≤ 4*(∫ t in sampleTimes, ∫ w, barPsi u k c C (Y (readTime h u N (N+1) t) w) ∂Qs)+ (1/4)*(4*e) at hi
  linarith only [hi]

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.uniform_ordinary_caps
#print axioms Unified.DotTakeover.EarlyWindow.bracket_tv
