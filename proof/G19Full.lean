import G19NativeWitness
import PhysicalDynamics27
import G19Masked

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv

noncomputable section
namespace SHEUnified.Group19.Killed.Full
open DotIntegrals.Future
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {V : Graph Ω Conv.Space} {S : Graph Ω ℝ}
    {K : Flow} {μ : Start Ω} {b u v' : Field Ω}

theorem strip_clock (t T : ℝ≥0) : strip t T ≤ Clock.spaceTime T := by
  rw [strip_eq,Conv.spaceTime_eq]
  exact Measure.restrict_mono (preimage_mono (Ioc_subset_Ioc (NNReal.coe_nonneg t) le_rfl)) le_rfl

theorem clipped_good (hu : good P F t T u) :
    Group16Stop.FieldL2 P F T (timeWindow t T u) := by
  have hp : PredictableField F u := hu.1
  refine ⟨hp.timeWindow t T,?_⟩
  filter_upwards [hu.2] with w hw
  have e : Couple.Lip.slice (timeWindow t T u) w =
      (Prod.fst ⁻¹' Ioc (t:ℝ) (T:ℝ)).indicator (read u w) := by
    ext p
    have h : p.1.toNNReal ∈ Ioc t T ↔ p ∈ Prod.fst ⁻¹' Ioc (t:ℝ) (T:ℝ) :=
      and_congr Real.lt_toNNReal_iff_coe_lt Real.toNNReal_le_iff_le_coe
    by_cases h' : p.1.toNNReal ∈ Ioc t T
    · simp [Couple.Lip.slice,timeWindow,h',h.mp h',read]
    simp [Couple.Lip.slice,timeWindow,h',mt h.mpr h',read]
  rw [e]
  rw [strip_eq] at hw
  exact ((memLp_indicator_iff_restrict (measurableSet_Ioc.preimage measurable_fst).nullMeasurableSet).mpr hw).mono_measure (LinearInputs16.time_le T)

theorem clipped_bound (hb : BoundedMultiplier F t T α b) :
    ∃ L, Theory10.Multiplier F univ (timeWindow t T b) L := by
  obtain ⟨L,hL,k⟩ := hb.bound
  have hp : PredictableField F b := hb.pred_b
  refine ⟨L,hp.timeWindow t T,hL,?_,by simp⟩
  intro s w y
  by_cases h : s ∈ Ioc t T
  · simpa [timeWindow,h] using k s h w y
  simp [timeWindow,h,hL]

theorem whole_bound (K : Flow) (T : ℝ≥0) : KernelBound (K.vector T) := by
  obtain ⟨B,hB⟩ := Conv.atom_bdd T
  refine ⟨(K.vector_meas T).stronglyMeasurable,B,(norm_nonneg _).trans (hB 0 0),?_⟩
  intro p
  refine le_trans ?_ (hB p.1.toNNReal p.2)
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne
  apply eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable
  filter_upwards [(K.column_mem T p).coeFn_toLp,K.column_dom T p] with q he hq
  unfold Flow.vector
  rw [he]
  exact hq

/-- Only the stochastic input uses this kernel. The source at the initial
time is handled by Flow.seed, with the actual initial measure. -/
def branch (K : Flow) : Theory10.Heat where
  atom T r y := if 0 < r then K.vector T (r,y) else 0
  meas T := Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((K.vector_meas T).comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)) measurable_const
  dom T r y := by
    by_cases h : 0 < r
    · filter_upwards [(K.column_mem T (r,y)).coeFn_toLp,K.column_dom T (r,y)] with p he hp
      simp only [if_pos h,Flow.vector,he]
      simpa only [Real.toNNReal_coe] using hp
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with p hp
    simp [h,hp]

/-- B115 also asks for backward rows for the *drift* operator. Here the
drift coefficient is zero, and the time-zero stochastic atom is zero. -/
def branchRows (K : Flow) : LinearInputs16.Rows (branch K) where
  kernel _ _ := 0
  meas := measurable_const
  read := by
    intro p _
    filter_upwards [LinearInputs16.reversed p (Lp.coeFn_zero ℝ 2 (volume : Measure Plane))] with q hq
    change 0 = (branch K).atom p.1.toNNReal 0 p.2 (p.1-q.1,q.2)
    simp only [branch,lt_self_iff_false,if_false,hq,Pi.zero_apply]

theorem exact_window (K : Flow) (b u : Field Ω) (t T : ℝ≥0) :
    Tail.window t T (asField (drive (K.vector T) b u)) =
    Tail.window 0 T (Theory10.drive (branch K) T (timeWindow t T b) (timeWindow t T u)) := by
  funext s w y
  by_cases h : s ∈ Ioc t T
  · have hs := lt_of_le_of_lt (show 0 ≤ t from bot_le) h.1
    have hz : s ∈ Ioc 0 T := ⟨hs,h.2⟩
    simp only [Tail.window,if_pos h,if_pos hz,asField,drive,read,Real.toNNReal_coe,
      Theory10.drive,if_pos hs,branch,timeWindow]
  by_cases hs : 0 < s <;> simp [Tail.window,h,Theory10.drive,timeWindow,hs]

end SHEUnified.Group19.Killed.Full
end
