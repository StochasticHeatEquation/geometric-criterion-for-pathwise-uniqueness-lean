import Unified.Theory11.Solution

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

structure Cutoffs (α : Index) (M : ℝ) where
  d : ℕ → ℝ
  pos : ∀ n, 0 < d n
  lt : ∀ n, d n < M
  anti : Antitone d
  zero : Tendsto d atTop (𝓝 0)
  fast : ∀ n : ℕ, (∫ z in Ioo 0 (d n), z^2 ∂marks α) ≤ (1/8:ℝ)^n

theorem cutoffs (α : Index) (hM : 0 < M) : Nonempty (Cutoffs α M) := by
  let d := fun n : ℕ => M / 2 * (1 / ((n:ℝ) + 1))
  have hp (n) : 0 < d n := by unfold d; positivity
  have hm (n) : d n < M := by
    have h : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (mul_le_of_le_one_right (half_pos hM).le h).trans_lt (half_lt_self hM)
  have ha : Antitone d := by
    intro n k h
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) _)) (half_pos hM).le
  have hz : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M/2)
  choose j hj using fun n : ℕ => eventually_atTop.1 ((small_second_limit α hp ha hz).eventually
    (gt_mem_nhds (show 0 < (1/8:ℝ)^n by positivity)))
  let k : ℕ → ℕ := Nat.rec (j 0) fun n b => max (b+1) (j (n+1))
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self (k n)) (le_max_left _ _)
  refine ⟨d ∘ k,fun n => hp _,fun n => hm _,ha.comp_monotone hk.monotone,
    hz.comp hk.tendsto_atTop,fun n => (hj n (k n) ?_).le⟩
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

omit [IsProbabilityMeasure μ] in
lemma envelope_sum {B : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (B n) μ)
    (hp : ∀ n ω, 0 ≤ B n ω) (hs : Summable fun n => ∫ ω, B n ω ∂μ) :
    ∃ G, Integrable G μ ∧ (∀ ω, 0 ≤ G ω) ∧ ∀ᵐ ω ∂μ, ∀ n, B n ω ≤ G ω := by
  let U := fun ω => ∑' n, ENNReal.ofReal (B n ω)
  have hm (n) := (hi n).aemeasurable.ennreal_ofReal
  have hu : AEMeasurable U μ := AEMeasurable.tsum hm
  have hf : (∫⁻ ω, U ω ∂μ) ≠ ∞ := by
    unfold U
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (hp _))]
    exact hs.tsum_ofReal_ne_top
  refine ⟨_,integrable_toReal_of_lintegral_ne_top hu hf,fun ω => ENNReal.toReal_nonneg,?_⟩
  filter_upwards [ae_lt_top' hu hf] with ω hw n
  have h := ENNReal.toReal_mono hw.ne (le_tsum
    (fun k => ENNReal.ofReal (B k ω)) n)
  rwa [ENNReal.toReal_ofReal (hp _ _)] at h

variable {V : ℕ → Ω → Path D}

lemma geometric_steps (q : Cutoffs α M)
    (hl : ∀ n, Layer P N (q.d n) M T (fun _ => ⊤) (V n))
    (init : ∀ n ω, V n ω 0 = a ω) (ia : Integrable (fun ω => ‖a ω‖^2) μ) :
    ∃ G, Integrable G μ ∧ (∀ ω, 0 ≤ G ω) ∧
      ∀ᵐ ω ∂μ, ∀ u ≤ T, ∀ n : ℕ,
        dist (V n ω u) (V (n+1) ω u) ≤ Real.sqrt (G ω) * (1/2:ℝ)^n := by
  obtain ⟨C,hC⟩ := lower_cauchy P N T M (∫ ω, ‖a ω‖^2 ∂μ)
  choose R hR hI using fun n => hC (q.pos (n+1)).le (q.anti (Nat.le_succ n)) (q.lt n)
    (hl (n+1)) (hl n) (ae_of_all _ fun ω => by rw [init,init])
    (by simpa only [init] using ia) (by simp only [init,le_refl])
  let B := fun n ω => (4:ℝ)^n * R n ω
  have hi (n) : Integrable (B n) μ := (hR n).1.const_mul _
  have hp (n ω) : 0 ≤ B n ω := mul_nonneg (by positivity) ((hR n).2.1 _)
  have hs : Summable (fun n => ∫ ω, B n ω ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (hp n)) _
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left |C|)
    intro n
    dsimp only [B]
    rw [integral_const_mul]
    calc
      _ ≤ 4^n * (|C| * (1/8:ℝ)^n) := mul_le_mul_of_nonneg_left
        ((hI n).trans (mul_le_mul (le_abs_self _) (q.fast n)
          (integral_nonneg (fun _ => sq_nonneg _)) (abs_nonneg _))) (by positivity)
      _ = _ := by rw [mul_left_comm,← mul_pow]; norm_num
  obtain ⟨G,ig,pg,hg⟩ := envelope_sum hi hp hs
  refine ⟨G,ig,pg,?_⟩
  filter_upwards [hg,ae_all_iff.mpr fun n => (hR n).2.2] with ω hw hv u hu n
  rw [dist_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (pg ω),← pow_mul,Nat.mul_comm,pow_mul]
  refine (hv n u hu).trans ?_
  calc
    _ = B n ω * ((1/2:ℝ)^2)^n := by
      unfold B
      rw [mul_comm ((4:ℝ)^n), mul_assoc,← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (hw n) (by positivity)

-- Specialize the private uniform closure argument in Unified.TailReconstruct.
variable {E : Type*} [NormedAddCommGroup E]

/-- Uniform convergence on every compact time interval preserves càdlàg paths. -/
theorem cadlag_limit [CompleteSpace E] {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E}
    (hc : ∀ n, IsCadlag (f n)) (hu : ∀ T, TendstoUniformlyOn f g atTop (Iic T)) :
    IsCadlag g := by
  constructor
  · intro t
    have ht : Iic (t+1) ∈ 𝓝 t := Iic_mem_nhds (by simp)
    have h := (hu (t+1)).tendstoUniformlyOnFilter.mono_right
      (show 𝓝[>] t ≤ 𝓟 (Iic (t+1)) from nhdsWithin_le_nhds.trans (le_principal_iff.mpr ht))
    exact h.tendsto_of_eventually_tendsto (.of_forall fun n => (hc n).isRightContinuous t)
      ((hu t).tendsto_at (mem_Iic.mpr le_rfl))
  · intro t
    rcases eq_or_neBot (𝓝[<] t) with hzero|hne
    · exact ⟨0,by simp [hzero]⟩
    choose L hL using fun n => (hc n).tendsto_nhdsLT t
    have ht : Iic t ∈ 𝓝[<] t := mem_of_superset self_mem_nhdsWithin Iio_subset_Iic_self
    have hC : CauchySeq L := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hu t).uniformCauchySeqOn
        (ε/2) (half_pos hε)
      refine ⟨N,fun m hm n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
      apply le_of_tendsto ((hL m).dist (hL n))
      filter_upwards [ht] with x hx using (hN m hm n hn x hx).le
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hC
    have h := (hu t).tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr ht)
    exact ⟨l,h.tendsto_of_eventually_tendsto (.of_forall hL) hl⟩


def steps (T : ℝ≥0) (v : ℕ → Path D) (C : ℝ) :=
  ∀ u ≤ T, ∀ n : ℕ, dist (v n u) (v (n+1) u) ≤ C * (1/2:ℝ)^n

def pointLimit (T : ℝ≥0) (v : ℕ → Path D) (u : ℝ≥0) :=
  limUnder atTop (fun n => v n (min T u))

lemma steps_error {v : ℕ → Path D} {C : ℝ} (h : steps T v C) (u : ℝ≥0) (n : ℕ) :
    dist (v n (min T u)) (pointLimit T v u) ≤ C * (1/2)^n / (1-1/2) := by
  have hl := h _ (min_le_left T u)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2:ℝ) C (by norm_num) hl)
  unfold pointLimit
  rw [hb.limUnder_eq]
  exact dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) hl hb n

lemma steps_uniform {v : ℕ → Path D} {C : ℝ} (h : steps T v C) (B : ℝ≥0) :
    TendstoUniformlyOn (fun n u => v n (min T u)) (pointLimit T v) atTop (Iic B) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have ht : Tendsto (fun n : ℕ => C * (1/2:ℝ)^n / (1-1/2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C).div_const (1-1/2)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn u _
  rw [dist_comm]
  exact (steps_error h u n).trans_lt hn

structure Regular (F : Filtration ℝ≥0 m) (a : Ω → State D) (X : Ω → Path D) : Prop where
  adapted : Adapted F (fun u ω => X ω u)
  paths : ∀ ω, IsCadlag (X ω)
  starts : ∀ ω, X ω 0 = a ω

structure Approx (μ : Measure Ω) (T : ℝ≥0) (V : ℕ → Ω → Path D) (X : Ω → Path D) : Prop where
  uniform : ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n => V n ω) (X ω) atTop (Iic T)
  error : ∃ R : ℕ → Ω → ℝ, (∀ n, Covers μ X (V n) T (R n)) ∧
    Tendsto (fun n => ∫ ω, R n ω ∂μ) atTop (𝓝 0)

variable [F.IsComplete μ]

omit [IsProbabilityMeasure μ] in
theorem regular_limit (hv : ∀ n, Regular F a (V n))
    (hg : ∀ᵐ ω ∂μ, ∃ C, steps T (fun n => V n ω) C) :
    ∃ X, Regular F a X ∧ ∀ᵐ ω ∂μ, X ω = pointLimit T (fun n => V n ω) := by
  classical
  let G := {ω | ∃ C, steps T (fun n => V n ω) C}
  let X : Ω → Path D := fun ω => if ω ∈ G then pointLimit T (fun n => V n ω)
    else fun _ => a ω
  refine ⟨X,⟨?_,?_,?_⟩,hg.mono fun ω hw => ite_eq_left (show ω ∈ G from hw)⟩
  · intro u
    have hm : MeasurableSet[F u] G :=
      (Filtration.IsComplete.measurableSet_of_null (μ := μ)
        (show μ Gᶜ = 0 from mem_ae_iff.mp hg) u).of_compl
    have ha : Measurable[F u] a := by
      rw [← funext (hv 0).starts]
      exact ((hv 0).adapted 0).mono (F.mono bot_le) le_rfl
    have hvu (n) : Measurable[F u] (fun ω => V n ω (min T u)) :=
      ((hv n).adapted _).mono (F.mono (min_le_right _ _)) le_rfl
    let : MeasurableSpace Ω := F u
    refine measurable_of_tendsto_metrizable (f := fun n ω =>
      if ω ∈ G then V n ω (min T u) else a ω) (fun n =>
        Measurable.ite hm (hvu n) ha) (tendsto_pi_nhds.mpr ?_)
    intro ω
    by_cases hw : ω ∈ G
    · simp only [X,hw,ite_true]
      obtain ⟨C,hC⟩ := hw
      exact (steps_uniform hC u).tendsto_at (mem_Iic.mpr le_rfl)
    · simp only [X,hw,ite_false]
      exact tendsto_const_nhds
  · intro ω
    unfold X
    split
    · next hw =>
      obtain ⟨C,hC⟩ := hw
      exact cadlag_limit (fun n => Unified.Tail.cadlag_min ((hv n).paths ω) T)
        (steps_uniform hC)
    · exact IsCadlag.const
  · intro ω
    simp only [X]
    split
    · simp only [pointLimit,min_eq_right (show (0:ℝ≥0) ≤ T from bot_le),fun n => (hv n).starts ω]
      exact tendsto_const_nhds.limUnder_eq
    · rfl



theorem approximate (q : Cutoffs α M) (hv : ∀ n, Driven P N (q.d n) M T a (V n))
    (ia : Integrable (fun ω => ‖a ω‖^2) μ) :
    ∃ X, Regular F a X ∧ Approx μ T V X := by
  have ht : IsStoppingTime F (fun _ => (⊤ : WithTop ℝ≥0)) := by intro u; simp
  have hl (n) : Layer P N (q.d n) M T (fun _ => ⊤) (V n) :=
    driven_layer (hv n) ht (q.pos n) (q.lt n) ia
  obtain ⟨G,hi,hp,hg⟩ := geometric_steps q hl (fun n => (hv n).starts) ia
  obtain ⟨X,hx,he⟩ := regular_limit (μ := μ) (V := V) (a := a) (F := F) (T := T)
    (fun n => ⟨(hv n).adapted,(hv n).paths,(hv n).starts⟩) (hg.mono fun ω hw =>
      ⟨Real.sqrt (G ω), hw⟩)
  let c := fun n : ℕ => ((1/2:ℝ)^n / (1-1/2))^2
  refine ⟨X,hx,⟨?_,fun n ω => G ω * c n,?_,?_⟩⟩
  · filter_upwards [hg,he] with ω hw h
    rw [h]
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (steps_uniform (v := fun n => V n ω)
      (T := T) (C := Real.sqrt (G ω)) hw T) δ hδ] with n hn u hu
    simpa only [min_eq_right (mem_Iic.mp hu)] using hn u hu
  · intro n
    refine ⟨hi.mul_const _,fun ω => mul_nonneg (hp ω) (sq_nonneg _),?_⟩
    filter_upwards [hg,he] with ω hw h u hu
    have hh := steps_error (v := fun n => V n ω) (T := T) (C := Real.sqrt (G ω)) hw u n
    rw [min_eq_right hu,← h,mul_div_assoc] at hh
    rw [dist_comm]
    simpa only [mul_pow,Real.sq_sqrt (hp ω),c] using pow_le_pow_left₀ dist_nonneg hh 2
  · simp_rw [integral_mul_const]
    have hc : Tendsto c atTop (𝓝 0) := by
      simpa [c] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const (1-1/2)).pow 2
    simpa using hc.const_mul (∫ ω, G ω ∂μ)


end Unified.Theory11
