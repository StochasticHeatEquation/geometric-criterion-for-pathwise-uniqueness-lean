import Unified.LinearUnique16.Edge
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C M : ℝ} {A : Heat}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ}

def width (n : ℕ) : ℝ≥0 := 1 / ((n:ℝ≥0) + 1)

def bin (n : ℕ) (s : ℝ≥0) : ℕ := ⌈s * ((n:ℝ≥0) + 1)⌉₊
def tick (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := min T ((i:ℝ≥0) / ((n:ℝ≥0) + 1))
def roundUp (T : ℝ≥0) (n : ℕ) (s : ℝ≥0) := tick T n (bin n s)

lemma tick_le (T : ℝ≥0) (n i : ℕ) : tick T n i ≤ T := min_le_left _ _

lemma le_roundUp {s : ℝ≥0} (h : s ≤ T) (n : ℕ) : s ≤ roundUp T n s :=
  le_min h ((le_div_iff₀ (by positivity : 0 < (n:ℝ≥0)+1)).mpr (Nat.le_ceil _))

lemma roundUp_le (T s : ℝ≥0) (n : ℕ) : roundUp T n s ≤ s + width n := by
  let a : ℝ≥0 := n + 1
  have ha : 0 < a := by unfold a; positivity
  refine (min_le_right T ((bin n s:ℝ≥0)/a)).trans ?_
  change (bin n s:ℝ≥0)/a ≤ s + 1/a
  rw [div_le_iff₀ ha,add_mul,div_mul_cancel₀ _ ha.ne']
  exact (Nat.ceil_lt_add_one (show 0 ≤ s*a from bot_le)).le

lemma width_zero : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma roundUp_tendsto {s : ℝ≥0} (h : s ≤ T) :
    Tendsto (fun n => roundUp T n s) atTop (𝓝 s) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x:=s)).add width_zero)
    (le_roundUp h) (roundUp_le T s)

lemma stop_meas (hs : IsStoppingTime F (liftTime σ)) :
    Measurable[hs.measurableSpace] σ := by
  refine measurable_of_Iic fun t => ?_
  have h : σ ⁻¹' Iic t = {ω | liftTime σ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_preimage,mem_Iic,mem_ofPred_eq,liftTime,WithTop.coe_le_coe]
  rw [h]
  exact hs.measurableSet_le' t

lemma stop_ambient (hs : IsStoppingTime F (liftTime σ)) : Measurable σ :=
  (stop_meas hs).mono hs.measurableSpace_le le_rfl

def bucket (σ : Ω → ℝ≥0) (n i : ℕ) := {ω | bin n (σ ω) = i}

lemma bucket_stop (hs : IsStoppingTime F (liftTime σ)) (n i : ℕ) :
    MeasurableSet[hs.measurableSpace] (bucket σ n i) := by
  have h : Monotone (bin n) := fun _ _ h =>
    Nat.ceil_mono (mul_le_mul_of_nonneg_right h zero_le)
  exact (h.measurable.comp (stop_meas hs)) (measurableSet_singleton i)

lemma partition_cost (P : Measure Ω) (hs : IsStoppingTime F (liftTime σ)) (n : ℕ)
    (g : Ω → ℝ≥0∞) :
    (∫⁻ ω, g ω ∂P) = ∑' i, ∫⁻ ω in bucket σ n i, g ω ∂P := by
  have hm (i : ℕ) : MeasurableSet (bucket σ n i) :=
    hs.measurableSpace_le _ (bucket_stop hs n i)
  have hd : Pairwise (fun i j => Disjoint (bucket σ n i) (bucket σ n j)) := by
    intro i j hij
    exact disjoint_left.mpr fun ω hi hj => hij
      ((show bin n (σ ω) = i from hi).symm.trans hj)
  have he : (⋃ i, bucket σ n i) = univ := by
    ext ω
    exact iff_of_true (mem_iUnion.mpr ⟨bin n (σ ω),rfl⟩) (mem_univ _)
  simpa only [he,Measure.restrict_univ] using lintegral_iUnion (μ:=P) hm hd g

def noiseGap (B : Integral P F T) (Q : Rows A) (D : Set ℝ)
    (b u v : ScalarField Ω) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  B.scalar (testField D Q f t b u) t ω - B.scalar (testField D Q f t b v) t ω

def gridError (B : Integral P F T) (Q : Rows A) (D : Set ℝ)
    (b u v : ScalarField Ω) (f : ℝ → ℝ) (σ : Ω → ℝ≥0) (j n : ℕ) (ω : Ω) :=
  let r := roundUp T n (σ ω)
  if r ≤ level T u v j ω then ‖noiseGap B Q D b u v f r ω‖ₑ ^ 2 else 0

lemma grid_cell (B : Integral P F T) (Q : Rows A) (σ : Ω → ℝ≥0) (j n i : ℕ)
    (D : Set ℝ) (b u v : ScalarField Ω) (f : ℝ → ℝ) :
    (bucket σ n i).indicator (gridError B Q D b u v f σ j n) =
      cellError B Q D b u v f j (bucket σ n i) (tick T n i) := by
  classical
  funext ω
  by_cases h : ω ∈ bucket σ n i
  · have hi : bin n (σ ω) = i := h
    rw [indicator_of_mem h]
    simp only [gridError,cellError,roundUp,hi,noiseGap,h,true_and]
  · rw [indicator_of_notMem h]
    simp only [cellError,h,false_and,ite_false]

lemma grid_meas [F.IsRightContinuous] (B : Integral P F T) (ha : ScalarAdapted B)
    (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hs : IsStoppingTime F (liftTime σ)) (hu : FieldL2 P F T u) (hv : FieldL2 P F T v)
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (j n : ℕ) :
    Measurable (gridError B Q D b u v f σ j n) := by
  let G := fun i (ω : Ω) => if tick T n i ≤ level T u v j ω then
      ‖noiseGap B Q D b u v f (tick T n i) ω‖ₑ ^ 2 else 0
  have h (i : ℕ) : Measurable (G i) := by
    have hx := (ha _ (test_input hd hD hf hm (tick T n i) hb hu) _ (tick_le T n i)).mono
      (F.le (tick T n i)) le_rfl
    have hy := (ha _ (test_input hd hD hf hm (tick T n i) hb hv) _ (tick_le T n i)).mono
      (F.le (tick T n i)) le_rfl
    exact Measurable.ite (measurableSet_le measurable_const
      (stop_ambient (level_stop (hu.sub hv).pred T j))) ((hx.sub hy).eNorm.pow_const _) measurable_const
  intro E hE
  have he : gridError B Q D b u v f σ j n ⁻¹' E =
      ⋃ i, bucket σ n i ∩ G i ⁻¹' E := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro hw
      exact ⟨bin n (σ ω),rfl,hw⟩
    · rintro ⟨i,hi,hw⟩
      have hi' : bin n (σ ω) = i := hi
      subst i
      exact hw
  rw [he]
  exact MeasurableSet.iUnion fun i => (hs.measurableSpace_le _ (bucket_stop hs n i)).inter (h i hE)

/-- The localized energy on the right of the stopping time. -/
def rightEnergy (T : ℝ≥0) (σ : Ω → ℝ≥0) (u v : ScalarField Ω) (j n : ℕ)
    (z : Ω × Plane) :=
  if σ z.1 < z.2.1.toNNReal ∧ z.2.1.toNNReal ≤ σ z.1 + width n then
    ‖slice (diffAt (level T u v j) u v) z.1 z.2‖ₑ ^ 2 else 0

lemma right_meas [F.IsRightContinuous] (hs : IsStoppingTime F (liftTime σ))
    (hu : FieldL2 P F T u) (hv : FieldL2 P F T v) (j n : ℕ) :
    Measurable (rightEnergy T σ u v j n) := by
  have h := hu.stopped hv (level_stop (hu.sub hv).pred T j)
  have ha : Measurable (fun z : Ω × Plane => σ z.1) := (stop_ambient hs).comp measurable_fst
  have hb : Measurable (fun z : Ω × Plane => z.2.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_snd.fst
  exact Measurable.ite ((measurableSet_lt ha hb).inter
    (measurableSet_le hb (ha.add measurable_const)))
    ((Tail.Pred.meas (H:=diffAt (level T u v j) u v) h.pred).eNorm.pow_const _) measurable_const

lemma short_energy [IsProbabilityMeasure P] [F.IsRightContinuous] (hs : IsStoppingTime F (liftTime σ))
    (hu : FieldL2 P F T u) (hv : FieldL2 P F T v) (j : ℕ) :
    Tendsto (fun n => ∫⁻ z, rightEnergy T σ u v j n z ∂P.prod (Clock.spaceTime T)) atTop (𝓝 0) := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  let g := diffAt (level T u v j) u v
  let z2 := fun z : Ω × Plane => ‖slice g z.1 z.2‖ₑ ^ 2
  have hp := hu.stopped hv (level_stop (hu.sub hv).pred T j)
  have hm : Measurable z2 := (Tail.Pred.meas (H:=g) hp.pred).eNorm.pow_const _
  have hfin : (∫⁻ z, z2 z ∂P.prod (Clock.spaceTime T)) ≠ ∞ := by
    rw [lintegral_prod _ hm.aemeasurable]
    exact level_l2 hu hv j
  have hbd (n : ℕ) : rightEnergy T σ u v j n ≤ᵐ[P.prod (Clock.spaceTime T)] z2 := by
    filter_upwards with z
    unfold rightEnergy
    split
    · exact le_rfl
    exact zero_le
  have hlim (z : Ω × Plane) : Tendsto (fun n => rightEnergy T σ u v j n z) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases h : σ z.1 < z.2.1.toNNReal
    · have ht : Tendsto (fun n => σ z.1 + width n) atTop (𝓝 (σ z.1)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x:=σ z.1)).add width_zero
      filter_upwards [ht.eventually (gt_mem_nhds h)] with n hn
      exact (ite_eq_right (fun h' => (not_le.mpr hn) h'.2)).symm
    · exact Eventually.of_forall fun n => (ite_eq_right (fun h' => h h'.1)).symm
  simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
    (μ:=P.prod (Clock.spaceTime T)) (f:=fun _ => 0) z2 (right_meas hs hu hv j)
      hbd hfin (ae_of_all _ hlim)

set_option maxHeartbeats 900000 in
theorem grid_estimate [IsProbabilityMeasure P] [F.IsRightContinuous] (B : Integral P F T)
    (ha : ScalarAdapted B) (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (B.vector (drive A T b v) T))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (j n : ℕ) :
    (∫⁻ ω, gridError B Q D b u v f σ j n ω ∂P) ≤
      (B.a:ℝ≥0∞) * (ENNReal.ofReal (M*L) ^ 2 *
        ∫⁻ z, rightEnergy T σ u v j n z ∂P.prod (Clock.spaceTime T)) := by
  classical
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  let g (ω : Ω) := ∫⁻ p, rightEnergy T σ u v j n (ω,p) ∂Clock.spaceTime T
  have he : (∫⁻ z, rightEnergy T σ u v j n z ∂P.prod (Clock.spaceTime T)) = ∫⁻ ω, g ω ∂P :=
    lintegral_prod _ (right_meas hs hu.1 hv.1 j n).aemeasurable
  rw [he,partition_cost P hs n,partition_cost P hs n g,← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro i
  dsimp only
  have hE := bucket_stop hs n i
  have hE' : MeasurableSet (bucket σ n i) := hs.measurableSpace_le _ hE
  rw [← lintegral_indicator hE',grid_cell]
  refine (endpoint_cell B ha Q hd hD hb hc hs hT hR hu hv hf hm (tick_le T n i) j hE).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← lintegral_indicator hE']
  apply lintegral_mono
  intro ω
  by_cases hω : ω ∈ bucket σ n i
  · rw [indicator_of_mem hω]
    have hi : bin n (σ ω) = i := hω
    have ht : tick T n i ≤ σ ω + width n := by
      rw [← hi]
      exact roundUp_le T (σ ω) n
    apply lintegral_mono
    intro p
    dsimp only [rightEnergy]
    by_cases h : ω ∈ bucket σ n i ∧ σ ω < p.1.toNNReal ∧ p.1.toNNReal ≤ tick T n i
    · rw [ite_eq_left h,ite_eq_left (And.intro h.2.1 (h.2.2.trans ht))]
    rw [ite_eq_right h]
    exact zero_le
  · rw [indicator_of_notMem hω]
    simp only [cellEnergy,hω,false_and,ite_false,lintegral_zero,le_refl]

theorem grid_liminf [IsProbabilityMeasure P] [F.IsRightContinuous] (B : Integral P F T)
    (ha : ScalarAdapted B) (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (B.vector (drive A T b v) T))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (j : ℕ) :
    ∀ᵐ ω ∂P, liminf (fun n => gridError B Q D b u v f σ j n ω) atTop = 0 := by
  have hx := short_energy hs hu.1 hv.1 j
  have h1 := ENNReal.Tendsto.const_mul hx
    (Or.inr (show ENNReal.ofReal (M*L)^2 ≠ ∞ from ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have h2 := ENNReal.Tendsto.const_mul h1
    (Or.inr (show (B.a:ℝ≥0∞) ≠ ∞ from ENNReal.coe_ne_top))
  rw [mul_zero,mul_zero] at h2
  let G := gridError B Q D b u v f σ j
  have h : Tendsto (fun n => ∫⁻ ω, G n ω ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) (grid_estimate B ha Q hd hD hb hc hs hT hR hu hv hf hm j)
  have hg : ∀ n, Measurable (G n) := grid_meas B ha Q hd hD hb hs hu.1 hv.1 hf hm j
  have hle : (∫⁻ ω, liminf (fun n => G n ω) atTop ∂P) ≤ 0 :=
    (lintegral_liminf_le hg).trans_eq h.liminf_eq
  exact (lintegral_eq_zero_iff (Measurable.liminf hg)).mp (nonpos_iff_eq_zero.mp hle)

theorem noise_liminf [IsProbabilityMeasure P] [F.IsRightContinuous] (B : Integral P F T)
    (ha : ScalarAdapted B) (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (B.vector (drive A T b u) T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (B.vector (drive A T b v) T))
    (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) :
    ∀ᵐ ω ∂P, liminf (fun n =>
      ‖noiseGap B Q D b u v f (roundUp T n (σ ω)) ω‖ₑ ^ 2) atTop = 0 := by
  have cover : ∀ᵐ ω ∂P, ∃ j, level T u v j ω = T :=
    cut_cover (σ:=fun _ => T) (hu.1.sub hv.1) (ae_of_all _ fun _ => le_rfl)
  filter_upwards [cover,ae_all_iff.mpr (grid_liminf B ha Q hd hD hb hc hs hT hR hu hv hf hm)]
    with ω hw he
  obtain ⟨j,hj⟩ := hw
  have eq : (fun n => gridError B Q D b u v f σ j n ω) =
      (fun n => ‖noiseGap B Q D b u v f (roundUp T n (σ ω)) ω‖ₑ ^ 2) := by
    funext n
    have h : roundUp T n (σ ω) ≤ level T u v j ω := by rw [hj]; exact tick_le T n _
    simp only [gridError,ite_eq_left h]
  rw [← eq]
  exact he j

end Unified.LinearInputs16.Unique
