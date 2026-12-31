import Unified.DotTakeover.StableActualArray
import Actual.RawMeas
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Actual.Family

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional
open scoped NNReal ENNReal Topology
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) {k : ℕ}
 
/-- The time-space rectangle used by the actual finiteNoise construction. -/
def strip (s t : ℝ≥0) (x y : ℝ) : Test :=
  (Ioc s t ×ˢ Ioc x y).indicator fun _ => 1

def read (L : Layer a k) (s t : ℝ≥0) (x y : ℝ) :=
  finiteNoise (Driven.observed D L) (select L (intensity a))
    (fun _ z => max z.2.2 0) (strip s t x y)

def integrand (L : Layer a k) (s t : ℝ≥0) (x y : ℝ) (p : Point) :=
  strip s t x y (p.1,p.2.1) * weight L p.2.2

lemma integrand_window (F : Filtration ℝ≥0 m) (L : Layer a k) (s t : ℝ≥0) (x y : ℝ) :
    SimpleWindow a F (fun z => integrand L s t x y z.2) := by
  refine ⟨?_,⟨k,?_⟩,
    ⟨window L t (Ioc x y) measurableSet_Ioc (by simp [Real.volume_Ioc]),?_⟩⟩
  · unfold MarkedPredictable
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) :=
      SheTheorem.Picard.predictable_time (F := F)
    have hs : Measurable (strip s t x y) :=
      measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ioc)
    exact (hs.comp ((ht.comp measurable_fst).prodMk measurable_snd.fst)).mul
      ((weight_meas L).comp measurable_snd.snd)
  · intro z
    by_cases hz : (z.2.1,z.2.2.1) ∈ Ioc s t ×ˢ Ioc x y
    · simpa only [integrand,strip,indicator_of_mem hz,one_mul] using weight_bound L z.2.2.2
    · simp [integrand,strip,hz]
  · intro z hz
    by_cases ht : (z.2.1,z.2.2.1) ∈ Ioc s t ×ˢ Ioc x y
    · have hu : z.2.2.2 ∉ L.S := fun h => hz ⟨⟨bot_le.trans_lt ht.1.1,ht.1.2⟩,ht.2,h⟩
      simp [integrand,weight,hu]
    · simp [integrand,strip,ht]

theorem read_eq (L : Layer a k) (s t : ℝ≥0) (x y : ℝ) :
    D.value (fun z => integrand L s t x y z.2) t = read D L s t x y := by
  funext ω
  have he (ν : Measure Point) :
      (∫ z in {z : Point | z.1 ≤ t}, integrand L s t x y z ∂ν) =
      finiteRead (select L ν) (fun z => max z.2.2 0) (strip s t x y) := by
    have hm : Measurable (fun z : Point => strip s t x y (z.1,z.2.1)) :=
      (show Measurable (strip s t x y) from measurable_const.indicator
        (measurableSet_Ioc.prod measurableSet_Ioc)).comp
          (measurable_fst.prodMk measurable_snd.fst)
    rw [finiteRead,select_read L ν (f := fun z => strip s t x y (z.1,z.2.1)) hm,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    · intro z hz
      have hn : (z.1,z.2.1) ∉ Ioc s t ×ˢ Ioc x y := fun h => hz h.1.2
      simp [integrand,strip,hn]
  exact congrArg₂ (· - ·) (he (D.N ω)) (he (intensity a))

theorem read_meas [F.IsComplete P] (L : Layer a k) (s t : ℝ≥0) (x y : ℝ) :
    Measurable (read D L s t x y) := by
  rw [← read_eq]
  exact (D.value_adapted (integrand_window F L s t x y) t).mono (F.le t) le_rfl

variable {j : ℕ → ℕ} (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)

include hj in
lemma retained {x y : ℝ} (hx : 0 < x) :
    ∀ᶠ n in atTop, Icc x y ⊆ (truncated a (hp n)).S := by
  have ht : Tendsto (fun n => (j n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj
  filter_upwards [ht.eventually (eventually_ge_atTop y),
    ht.eventually (eventually_ge_atTop (1/x))] with n hn hn' z hz
  have hk := hp n
  exact ⟨le_trans ((div_le_iff₀ (by positivity : (0:ℝ) < j n)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hx).mp hn')) hz.1,hz.2.trans hn⟩

include hj in
theorem strip_approx (F : Filtration ℝ≥0 m) (s t : ℝ≥0) (x y : ℝ) :
    Approx a F (fun z => boxMark s t x y z.2)
      (fun n z => integrand (truncated a (hp n)) s t x y z.2) := by
  have he (p : Point) :
      boxMark s t x y p = strip s t x y (p.1,p.2.1) * max p.2.2 0 := by
    simp only [strip,boxMark,indicator,mem_prod,mem_Ioi]
    by_cases ht : p.1 ∈ Ioc s t <;> by_cases hx : p.2.1 ∈ Ioc x y <;>
      by_cases hz : 0 < p.2.2 <;> simp [ht,hx,hz,le_of_not_gt]
    exact hz.le
  refine ⟨fun _ => integrand_window _ _ _ _ _ _,?_,?_⟩
  · intro n z
    rw [he]
    by_cases hz : z.2.2.2 ∈ (truncated a (hp n)).S
    · unfold integrand weight
      rw [indicator_of_mem hz,max_eq_left (show 0 ≤ z.2.2.2 from
        ((truncated a (hp n)).limits _ hz).1)]
      exact le_rfl
    · simp [integrand,weight,hz]
      positivity
  · intro z
    rw [he]
    apply tendsto_const_nhds.congr'
    by_cases hz : 0 < z.2.2.2
    · filter_upwards [retained (a := a) hp hj (y := z.2.2.2) hz] with n hn
      unfold integrand weight
      rw [indicator_of_mem (hn (left_mem_Icc.mpr le_rfl)),max_eq_left hz.le]
      rfl
    · filter_upwards with n
      have hk := hp n
      have hn : z.2.2.2 ∉ (truncated a (hp n)).S :=
        fun h => hz (lt_of_lt_of_le (by positivity : 0 < 1/(j n:ℝ)) h.1)
      simp [integrand,weight,hn,max_eq_right (le_of_not_gt hz)]

include hj in
theorem stable_integral_coordinate [F.IsComplete P] (s t : ℝ≥0) (x y : ℝ) :
    TendstoInMeasure P (fun n => read D (truncated a (hp n)) s t x y) atTop
      (boxValue D s t x y) := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  have hi := (exists_box D s t x y).choose_spec
  have ht := (D.approx_iff hi.localCost hi.predictable
    (strip_approx (a := a) hp hj F s t x y) _).mpr hi.isIntegral t _ (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun n => measure_mono ?_)
  intro ω hw
  refine ⟨t,le_rfl,(half_lt_self hε).trans_le ?_⟩
  rw [read_eq]
  simpa only [mem_ofPred_eq,boxValue,Real.norm_eq_abs] using hw

/-- A finite intensity count on the observed point measure of the same layer. -/
def counter {c : Side} (a : Index) (hk : 0 < k) (i : Address c) :
    Driven.Observation (truncated a hk) where
  carrier := (asWindow a i).carrier
  measurable := (asWindow a i).measurable
  finite := by
    rw [select,Measure.map_apply (relabel_meas _) (asWindow a i).measurable,
      Measure.restrict_apply (relabel_meas _ (asWindow a i).measurable)]
    exact ne_top_of_le_ne_top (asWindow a i).finite
      (measure_mono (show _ ⊆ (asWindow a i).carrier from fun p h => h.1))

def observedCount {c : Side} (hk : 0 < k) (i : Address c) : Ω → ℕ :=
  Driven.count D (truncated a hk) (counter a hk i)

theorem count_version {c : Side} (hk : 0 < k) (i : Address c) :
    ∀ᵐ ω ∂P, Driven.observed D (truncated a hk) ω (asWindow a i).carrier =
      (observedCount D hk i ω : ℝ≥0∞) :=
  (Driven.projected_count D (truncated a hk) (counter a hk i)).1

include hj in
theorem count_eventually {c : Side} (i : Address c) :
    ∀ᶠ n in atTop, observedCount D (hp n) i = D.count (asWindow a i) := by
  have hpos : 0 < (i.1.1.2.2 : ℝ) := by exact_mod_cast i.property.2.1
  filter_upwards [retained (a := a) hp hj (y := (i.1.2.2.2:ℝ)) hpos] with n hn
  apply congrArg D.count
  have he : (Driven.pullback (truncated a (hp n)) (counter a (hp n) i)).carrier =
      (asWindow a i).carrier := by
    ext p
    exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _,mem_univ _,
      hn ⟨le_of_lt h.2.2.1,h.2.2.2⟩⟩⟩
  exact (show ∀ A B : Window a, A.carrier = B.carrier → A = B from by
    rintro ⟨A,hA,hf⟩ ⟨B,hB,hg⟩ h
    cases (show A = B from h)
    rfl) _ _ he

def sheetRead (L : Layer a k) {c : Side} (i : Sheet c) : Ω → ℝ :=
  read D L (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2

def stableFinite (hk : 0 < k) (c : Side) (ω : Ω) : Data c :=
  (fun i => sheetRead D (truncated a hk) i ω, fun i => observedCount D hk i ω)

theorem stableFinite_meas [F.IsComplete P] (hk : 0 < k) (c : Side) :
    Measurable (stableFinite D hk c) :=
  (measurable_pi_iff.mpr fun i : Sheet c => read_meas D _ (startQ i.1)
    (stopQ i.1) i.1.2.1 i.1.2.2).prodMk
    (measurable_pi_iff.mpr fun i : Address c =>
      (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
        (D.measurable (Driven.pullback _ (counter a hk i))))

open TopologicalSpace SHEClosed.Actual.Tight

omit [IsProbabilityMeasure P] in
private lemma common_subsequence {ι : Type*} [Countable ι]
    {X : ℕ → Ω → ι → ℝ} {Y : Ω → ι → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun n ω => X n ω i) atTop (fun ω => Y ω i)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ ω ∂P, Tendsto (fun k => X (u k) ω) atTop (𝓝 (Y ω)) := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  let A (k : ℕ) := ((finite_le_nat k).preimage (f := e) he.injOn).toFinset
  let B (k n : ℕ) (i : ι) := {ω | (1/2:ℝ)^k ≤ ‖X n ω i - Y ω i‖}
  have ht (k : ℕ) : Tendsto (fun n => P (⋃ i ∈ A k, B k n i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) (fun n => measure_biUnion_finset_le (A k) (B k n))
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum (f := fun i n => P (B k n i))
      (a := fun _ => (0:ℝ≥0∞)) (A k) (fun i _ =>
        (tendstoInMeasure_iff_norm.mp (h i)) ((1/2:ℝ)^k) (by positivity)))
  obtain ⟨u,hu,hw⟩ := outer_diagonal (B := fun k n => ⋃ i ∈ A k, B k n i) ht
  refine ⟨u,hu,?_⟩
  filter_upwards [hw] with ω hω
  refine tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [hω,eventually_ge_atTop (e i)] with k hk hi
  have hi' : i ∈ A k := by simpa [A] using hi
  rw [dist_eq_norm]
  exact le_of_not_ge (fun hb => hk (mem_iUnion₂.mpr ⟨i,hi',hb⟩))

include hj in
theorem stable_fixed [F.IsComplete P] (c : Side) :
    TendstoInDistribution (fun n => stableFinite D (hp n) c) atTop
      (fullArray D c) (fun _ => P) P := by
  let := metrizableSpaceMetric (Data c)
  have hm n := stableFinite_meas D (hp n) c
  refine TendstoInMeasure.tendstoInDistribution ?_ (fun n => (hm n).aemeasurable)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).mpr
  intro f hf
  have hi (i : Sheet c) : TendstoInMeasure P (fun n ω => (stableFinite D (hp (f n)) c ω).1 i)
      atTop (fun ω => (fullArray D c ω).1 i) :=
    (stable_integral_coordinate D hp hj (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2).comp
      hf.tendsto_atTop
  obtain ⟨u,hu,hw⟩ := common_subsequence (X := fun n ω => (stableFinite D (hp (f n)) c ω).1)
    (Y := fun ω => (fullArray D c ω).1) hi
  refine ⟨u,hu,?_⟩
  filter_upwards [hw] with ω hω
  refine Tendsto.prodMk_nhds hω (tendsto_pi_nhds.mpr fun i => ?_)
  apply tendsto_const_nhds.congr'
  filter_upwards [(hf.tendsto_atTop.comp hu.tendsto_atTop).eventually
    (count_eventually D hp hj i)] with n hn
  exact congrArg (fun g : Ω → ℕ => (g ω : ℝ)) hn.symm

theorem tight_of_distribution {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {X : ∀ n, Ωn n → E} {Y : Ω → E}
    (h : TendstoInDistribution X atTop Y Pn P) : TightRV Pn X := by
  let := upgradeIsCompletelyMetrizable E
  have hp (n) : IsProbabilityMeasure ((Pn n).map (X n)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  let p := fun n => ((Pn n).map (X n)).toProbabilityMeasure
  have hc : IsCompact (closure (Set.range p)) := by
    apply IsCompact.of_isClosed_subset h.tendsto.isCompact_insert_range isClosed_closure
    exact closure_minimal (subset_insert _ _) h.tendsto.isCompact_insert_range.isClosed
  have ht := isTightMeasureSet_of_isCompact_closure hc
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht
  intro ε hε
  obtain ⟨K,hK,hb⟩ := ht ε hε
  refine ⟨K,hK,fun n => ?_⟩
  have he := hb ((Pn n).map (X n)) ⟨p n,mem_range_self n,rfl⟩
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hK.measurableSet.compl] at he
  exact he

include hj in
theorem stable_noise_fixed [F.IsComplete P] (c : Side) :
    TendstoInDistribution (fun n => stableFinite D (hp n) c) atTop
      (fullArray D c) (fun _ => P) P ∧
    TightRV (fun _ => P) (fun n => stableFinite D (hp n) c) :=
  ⟨stable_fixed D hp hj c,tight_of_distribution (stable_fixed D hp hj c)⟩

end Group17.Noise
#print axioms Group17.Noise.read_eq
#print axioms Group17.Noise.count_version
#print axioms Group17.Noise.count_eventually
#print axioms Group17.Noise.stable_integral_coordinate
#print axioms Group17.Noise.stable_noise_fixed
