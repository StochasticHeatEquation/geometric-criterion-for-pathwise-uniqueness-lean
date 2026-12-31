import Unified.Theory10.KilledLaw

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10


namespace Window
variable (V : Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W)

def occ (T : ℝ≥0) (q : ℝ≥0 × ℝ) : Measure (ℝ × Traj) :=
  ((volume : Measure ℝ).restrict (Ioo (q.1:ℝ) T)).prod W

def lag (q : ℝ≥0 × ℝ) (r : ℝ) : Lag := (r - q.1,q.2)

def observe (q : ℝ≥0 × ℝ) (z : ℝ × Traj) :=
  (z.1,endpoint (lag q z.1) z.2)

def liveTime (q : ℝ≥0 × ℝ) : Set (ℝ × Traj) :=
  (fun z => (lag q z.1,z.2)) ⁻¹' survives V.V

theorem liveTime_meas (q : ℝ≥0 × ℝ) : MeasurableSet (V.liveTime q) := by
  have h : Measurable (fun z : ℝ × Traj => (lag q z.1,z.2)) := by unfold lag; fun_prop
  exact h (survives_open V.opened).measurableSet

theorem observe_meas (q : ℝ≥0 × ℝ) : Measurable (observe q) := by
  have h : Measurable (fun z : ℝ × Traj => (lag q z.1,z.2)) := by unfold lag; fun_prop
  exact measurable_fst.prodMk (endpoint_meas.comp h)

def slab (k : Lag → ℝ → ℝ) (T : ℝ≥0) (q : ℝ≥0 × ℝ) (p : ℝ × ℝ) :=
  if (q.1:ℝ) < p.1 ∧ p.1 < (T:ℝ) then k (lag q p.1) p.2 else 0

theorem slab_meas {k : Lag → ℝ → ℝ} (hk : Measurable (Function.uncurry k)) (T : ℝ≥0) :
    Measurable (Function.uncurry (slab k T)) := by
  have h : Measurable (fun z : (ℝ≥0 × ℝ) × ℝ × ℝ => (lag z.1 z.2.1, z.2.2)) := by
    unfold lag
    fun_prop
  exact Measurable.ite ((measurableSet_lt
    (measurable_coe_nnreal_real.comp measurable_fst.fst) measurable_snd.fst).inter
    (measurableSet_lt measurable_snd.fst measurable_const)) (hk.comp h) measurable_const

theorem occupation_rows {k : Lag → ℝ → ℝ} (hk : Measurable (Function.uncurry k))
    (law : ∀ l : Lag, 0 < l.1 → volume.withDensity (fun x => ‖k l x‖ₑ) = V.trans W l)
    (T : ℝ≥0) (q : ℝ≥0 × ℝ) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∫⁻ p in B, ‖slab k T q p‖ₑ ∂volume) =
      occ W T q (V.liveTime q ∩ observe q ⁻¹' B) := by
  have hs : Measurable (slab k T q) := (slab_meas hk T).comp measurable_prodMk_left
  rw [occ,Measure.prod_apply ((V.liveTime_meas q).inter (observe_meas q hB)),
    Measure.volume_eq_prod,← lintegral_indicator hB,lintegral_prod _ (hs.eNorm.indicator hB).aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro r
  by_cases hr : (q.1:ℝ) < r ∧ r < (T:ℝ)
  · rw [indicator_of_mem (show r ∈ Ioo (q.1:ℝ) T from hr)]
    have hsec : MeasurableSet (Prod.mk r ⁻¹' B) := measurable_prodMk_left hB
    have er : (∫⁻ x, B.indicator (fun p => ‖slab k T q p‖ₑ) (r,x)) =
        V.trans W (lag q r) (Prod.mk r ⁻¹' B) := by
      rw [← law _ (sub_pos.mpr hr.1),withDensity_apply _ hsec,← lintegral_indicator hsec]
      apply lintegral_congr
      intro x
      simp only [indicator,slab,ite_eq_left hr]
      rfl
    rw [er,V.trans_eval W _ hsec,inter_comm]
    rfl
  rw [indicator_of_notMem (show r ∉ Ioo (q.1:ℝ) T from hr)]
  simp [indicator,slab,hr]

include bm in
theorem free_occupation (T : ℝ≥0) (q : ℝ≥0 × ℝ) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∫⁻ p in B, ‖Unified.Conv.atom T q.1 q.2 p‖ₑ ∂volume) =
      occ W T q (observe q ⁻¹' B) := by
  let k := fun (l : Lag) x => heatKernel l.1 (l.2 - x)
  have hk : Measurable (Function.uncurry k) := by
    unfold Function.uncurry k heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst) _ measurable_const
    fun_prop
  have law (l : Lag) (hl : 0 < l.1) :
      volume.withDensity (fun x => ‖k l x‖ₑ) = whole.trans W l := by
    rw [free_law W bm l hl]
    congr 1
    funext x
    exact (ofReal_norm _).symm.trans (congrArg ENNReal.ofReal
      (Real.norm_of_nonneg (heatKernel_nonneg _ _)))
  have h := whole.occupation_rows W hk law T q B hB
  have hs : whole.liveTime q = univ := by ext; simp [liveTime,survives,whole]
  rw [hs,univ_inter] at h
  refine (lintegral_congr_ae ?_).trans h
  filter_upwards [ae_restrict_of_ae (s := B) (Unified.Conv.atom_ae T q.1 q.2)] with p hp
  rw [hp]
  rfl

def pathDensity (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W) :
    KilledDensity (ℝ × Traj) where
  k := slab (V.density W)
  meas := slab_meas (V.density_meas W)
  occupation := occ W
  obs := fun _ q => observe q
  alive := fun _ q => V.liveTime q
  free := free_occupation W bm
  killed := V.occupation_rows W (V.density_meas W) (V.density_law W bm)

end Window
end Unified.Theory10
