import G19Schedule
import Unified.TailCountable

open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace

noncomputable section
namespace SHEUnified.Group19.Killed

variable {t T : ℝ≥0}

scoped instance hMeasurable : MeasurableSpace (H t T) := borel (H t T)
scoped instance hBorel : BorelSpace (H t T) := ⟨rfl⟩
scoped instance hSecond : SecondCountableTopology (H t T) := by
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  unfold H strip
  exact Lp.SecondCountableTopology

theorem strip_eq (t T : ℝ≥0) :
    strip t T = (volume : Measure Plane).restrict (Prod.fst ⁻¹' Ioc (t:ℝ) (T:ℝ)) := by
  rw [strip,Measure.volume_eq_prod ℝ ℝ,Measure.restrict_prod_eq_prod_univ]
  congr 1
  ext
  simp

theorem strip_le (t T : ℝ≥0) : strip t T ≤ (volume : Measure Plane) := by
  rw [strip_eq]
  exact Measure.restrict_le_self

def pt (q : Plane) : Plane := ((q.1.toNNReal:ℝ),q.2)

theorem pt_meas : Measurable pt :=
  (NNReal.continuous_coe.measurable.comp measurable_fst.real_toNNReal).prodMk measurable_snd

namespace Row

/-- Only the terminal time slice is removed in the Hilbert-valued field.
The independent mass read below includes the terminal time. -/
def raw (A : Row) (T : ℝ≥0) (q p : Plane) :=
  if p.1 < (T:ℝ) then A.val (pt q) p else 0

theorem raw_meas (A : Row) (T : ℝ≥0) :
    Measurable (Function.uncurry (A.raw T)) :=
  Measurable.ite (measurableSet_lt measurable_snd.fst measurable_const)
    (A.meas.comp ((pt_meas.comp measurable_fst).prodMk measurable_snd)) measurable_const

theorem dom (A : Row) (t T : ℝ≥0) (q : Plane) :
    ∀ᵐ p ∂strip t T, ‖A.raw T q p‖ ≤ ‖Unified.Conv.atom T q.1.toNNReal q.2 p‖ := by
  filter_upwards [ae_mono (strip_le t T) (Unified.Conv.atom_ae T q.1.toNNReal q.2)]
    with p hp
  rw [hp,raw]
  by_cases ht : p.1 < (T:ℝ)
  · rw [if_pos ht,Real.norm_of_nonneg (A.nonneg _ _)]
    have h := A.upper (pt q) p
    by_cases hv : (q.1.toNNReal:ℝ) < p.1
    · simp only [pt,hv,ht,true_and,ite_true,Real.norm_eq_abs] at h ⊢
      exact h.trans (le_abs_self _)
    · simp only [pt,hv,ht,false_and,ite_false,norm_zero] at h ⊢
      exact h
  · simp [ht]

theorem mem (A : Row) (t T : ℝ≥0) (q : Plane) : MemLp (A.raw T q) 2 (strip t T) :=
  ((Lp.memLp (Unified.Conv.atom T q.1.toNNReal q.2)).mono_measure (strip_le t T)).mono
    ((A.raw_meas T).comp measurable_prodMk_left).aestronglyMeasurable (A.dom t T q)

def vector (A : Row) (t T : ℝ≥0) (q : Plane) : H t T := (A.mem t T q).toLp _

theorem vector_ae (A : Row) (t T : ℝ≥0) (q : Plane) :
    ⇑(A.vector t T q) =ᵐ[strip t T] A.raw T q := (A.mem t T q).coeFn_toLp

theorem vector_norm (A : Row) (t T : ℝ≥0) (q : Plane) :
    ‖A.vector t T q‖ ≤ ‖Unified.Conv.atom T q.1.toNNReal q.2‖ := by
  let x := Unified.Conv.atom T q.1.toNNReal q.2
  have hx := (Lp.memLp x).mono_measure (strip_le t T)
  refine le_trans (b := ‖hx.toLp x‖) ?_ ?_
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [A.vector_ae t T q,hx.coeFn_toLp,A.dom t T q] with p he hf hd
    rw [he,hf]
    exact hd
  · change ‖hx.toLp x‖ ≤ ‖x‖
    rw [Lp.norm_toLp,Lp.norm_def]
    exact ENNReal.toReal_mono ((memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp (Lp.memLp x)).ne (eLpNorm_mono_measure _ (strip_le t T))

theorem vector_read (A : Row) (t T : ℝ≥0) (x : H t T) :
    Measurable (fun q => ⟪x,A.vector t T q⟫_ℝ) := by
  have h : Measurable (fun z : Plane × Plane => A.raw T z.1 z.2 * x z.2) :=
    (A.raw_meas T).mul ((Lp.stronglyMeasurable x).measurable.comp measurable_snd)
  have e : (fun q => ⟪x,A.vector t T q⟫_ℝ) =
      (fun q => ∫ p, A.raw T q p * x p ∂strip t T) := by
    funext q
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.vector_ae t T q] with p hp
    simp [hp,mul_comm]
  rw [e]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := strip t T)).measurable

theorem vector_bound (A : Row) (t T : ℝ≥0) : KernelBound (A.vector t T) := by
  classical
  obtain ⟨C,hC⟩ := Unified.Conv.atom_bdd T
  refine ⟨?_,C,(norm_nonneg _).trans (hC 0 0),
    fun q => (A.vector_norm t T q).trans (hC _ _)⟩
  obtain ⟨s,hs,⟨b⟩⟩ := Unified.Tail.basis_exists (H t T)
  letI : Countable s := hs.to_subtype
  obtain ⟨w,hw⟩ := exists_seq_tendsto (atTop : Filter (Finset s))
  apply Measurable.stronglyMeasurable
  apply measurable_of_tendsto_metrizable (f := fun n q =>
    ∑ i ∈ w n, (b.repr (A.vector t T q)) i • b i)
  · intro n
    apply Finset.measurable_fun_sum
    intro i _
    simp only [HilbertBasis.repr_apply_apply]
    exact (A.vector_read t T (b i)).smul measurable_const
  exact tendsto_pi_nhds.mpr fun q => (b.hasSum_repr (A.vector t T q)).comp hw

def total (A : Row) (s : ℝ≥0) (q : Plane) := ∫ z : ℝ, A.val q (s,z)

theorem total_meas (A : Row) (s : ℝ≥0) : Measurable (A.total s) := by
  have h : Measurable (fun x : Plane × ℝ => A.val x.1 (s,x.2)) :=
    A.meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem total_le (A : Row) (s : ℝ≥0) (q : Plane) : ‖A.total s q‖ ≤ 1 := by
  unfold total
  by_cases h : q.1 < (s:ℝ)
  · have hk := integrable_heatKernel_sub (sub_pos.mpr h) q.2
    have hm : Measurable (fun z : ℝ => A.val q (s,z)) :=
      A.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hu (z : ℝ) : A.val q (s,z) ≤ heatKernel ((s:ℝ)-q.1) (q.2-z) :=
      A.upper_pos (p := (s,z)) h
    have hi : Integrable (fun z : ℝ => A.val q (s,z)) :=
      hk.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (A.nonneg _ _)]
        exact hu z)
    rw [Real.norm_of_nonneg (integral_nonneg fun z => A.nonneg _ _)]
    exact (integral_mono hi hk hu).trans_eq (integral_heatKernel_sub (sub_pos.mpr h) q.2)
  · have e : ∀ z : ℝ, A.val q (s,z) = 0 := fun z => A.late (p := (s,z)) h
    simp [e]

end Row

namespace Plan

def mass (J : Plan) (s : ℝ≥0) (q : Plane) : ℝ :=
  if q.1 = (s:ℝ) then (J.atTime s).win.V.indicator (fun _ => (1:ℝ)) q.2
  else J.row.total s q

theorem mass_bound (J : Plan) (s : ℝ≥0) : KernelBound (J.mass s) := by
  refine ⟨?_,1,zero_le_one,?_⟩
  · have h : Measurable (fun y : ℝ => (J.atTime s).win.V.indicator (fun _ => (1:ℝ)) y) :=
      measurable_const.indicator (J.atTime s).win.opened.measurableSet
    exact (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (h.comp measurable_snd) (J.row.total_meas s)).stronglyMeasurable
  · intro q
    by_cases h : q.1 = (s:ℝ)
    · by_cases a : q.2 ∈ (J.atTime s).win.V <;> simp [mass,h,a]
    · simpa only [mass,if_neg h] using J.row.total_le s q

def seed (J : Plan) (t : ℝ≥0) (μ : FiniteMeasure ℝ) (p : Plane) :=
  ∫ y in J.first.win.V, J.row.val (t,y) p ∂μ.toMeasure

def massSeed (J : Plan) (t s : ℝ≥0) (μ : FiniteMeasure ℝ) :=
  ∫ y in J.first.win.V, J.mass s (t,y) ∂μ.toMeasure

theorem nesting (J : Plan) (h : J.legal t T) (s : ℝ≥0) :
    J.first.win.V ⊆ (J.atTime s).win.V := by
  induction J generalizing t with
  | last D => exact Set.Subset.rfl
  | step D r tail ih =>
    simp only [legal] at h
    simp only [first,atTime]
    split
    · exact Set.Subset.rfl
    · exact h.2.2.1.trans (ih h.2.2.2)

theorem massSeed_initial (J : Plan) (h : J.legal t T) (μ : FiniteMeasure ℝ) :
    J.massSeed t t μ = μ.toMeasure.real J.first.win.V := by
  have e : J.massSeed t t μ = ∫ _y in J.first.win.V, (1:ℝ) ∂μ.toMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem J.first.win.opened.measurableSet] with y hy
    simp [mass,J.nesting h t hy]
  rw [e,setIntegral_const,smul_eq_mul,mul_one]

def system (J : Plan) (t T : ℝ≥0) {Ω : Type*}
    (v : Integral Ω (H t T)) (a : Integral Ω ℝ) : Dynamics Ω t T where
  seed := J.seed t
  massSeed := J.massSeed t
  seed_zero := by intro p; simp [seed]
  mass_zero := by intro s; simp [massSeed]
  kernel := J.row.vector t T
  massKernel := J.mass
  vector := v
  scalar := a

theorem bounds (J : Plan) (t T : ℝ≥0) {Ω : Type*}
    (v : Integral Ω (H t T)) (a : Integral Ω ℝ) :
    BoundedKernels (J.system t T v a) :=
  ⟨J.row.vector_bound t T,fun s _ => J.mass_bound s⟩

end Plan
end SHEUnified.Group19.Killed
end
