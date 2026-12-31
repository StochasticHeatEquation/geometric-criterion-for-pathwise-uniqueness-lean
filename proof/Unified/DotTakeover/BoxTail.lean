import Unified.DotTakeover.EigenBridge
import Unified.Local17.PhysicalHalf

/-!
Original box-eigenfunction-tail and box-return downstream lemmas.
The still-unproved spectral witness enters only through its displayed
vague-extension, eigenfunction and wider-weight conclusions.
No approximation of the physical kernel or moments is used.
-/
noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal ContDiff CompactlySupported
namespace Unified.DotTakeover.BoxTail

open Unified.Local17.Physical
open SHEUnified.R5B SHEUnified.EigenBridge
open Unified.Theory06.Vague (Part)
def Kbox (L : ℝ) : Set FM := {μ | L⁻¹ ≤ moment μ 1 ∧ moment μ 128 ≤ L}
def auxiliary (l m : ℝ) (μ : FM) := moment μ 128 ^ l * (1 + moment μ 1) ^ (-m)
def W (μ : FM) := wide μ + auxiliary (1/8) 8 μ + auxiliary (3/4) 8 μ + auxiliary (1/4) 6 μ

theorem y_nonneg (μ : FM) : 0 ≤ moment μ 128 := integral_nonneg fun _ => heatKernel_nonneg _ _
theorem z_nonneg (μ : FM) : 0 ≤ moment μ 1 := integral_nonneg fun _ => heatKernel_nonneg _ _
theorem y_pos {μ : FM} (h : μ ≠ 0) : 0 < moment μ 128 := yp ⟨μ,h⟩
theorem z_pos {μ : FM} (h : μ ≠ 0) : 0 < moment μ 1 := zp ⟨μ,h⟩
theorem auxiliary_nonneg (l m : ℝ) (μ : FM) : 0 ≤ auxiliary l m μ :=
  mul_nonneg (Real.rpow_nonneg (y_nonneg μ) _) (Real.rpow_nonneg (by linarith [z_nonneg μ]) _)
theorem wide_nonneg (μ : FM) : 0 ≤ wide μ := auxiliary_nonneg (1/4) 8 μ
theorem W_nonneg (μ : FM) : 0 ≤ W μ := by
  unfold W
  exact add_nonneg (add_nonneg (add_nonneg (wide_nonneg μ) (auxiliary_nonneg (1/8) 8 μ))
    (auxiliary_nonneg (3/4) 8 μ)) (auxiliary_nonneg (1/4) 6 μ)
theorem wide_le_W (μ : FM) : wide μ ≤ W μ := by
  unfold W
  linarith [auxiliary_nonneg (1/8) 8 μ,auxiliary_nonneg (3/4) 8 μ,auxiliary_nonneg (1/4) 6 μ]
theorem W_pos {μ : FM} (h : μ ≠ 0) : 0 < W μ := by
  refine lt_of_lt_of_le ?_ (wide_le_W μ)
  unfold wide
  exact mul_pos (Real.rpow_pos_of_pos (y_pos h) _) (Real.rpow_pos_of_pos (by linarith [z_nonneg μ]) _)
theorem W_zero : W 0 = 0 := by
  simp [W,wide,auxiliary,moment_zero,Real.zero_rpow]

theorem Kbox_mono {L M : ℝ} (hl : 0 < L) (hle : L ≤ M) : Kbox L ⊆ Kbox M := by
  intro μ h
  exact ⟨(inv_anti₀ hl hle).trans h.1,h.2.trans hle⟩

/-- A compactly supported test is bounded by a multiple of p_1, not only p_128. -/
theorem compact_test_narrow (g : SmoothTest) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ μ : FM, |∫ x, g.val x ∂(μ : Measure ℝ)| ≤ C * moment μ 1 := by
  have c := g.property.1.continuous.div (continuous_heatKernel zero_lt_one)
    (fun x => (heatKernel_pos zero_lt_one x).ne')
  have s : HasCompactSupport (fun x => g.val x / heatKernel 1 x) := by
    simp_rw [div_eq_mul_inv]
    exact g.property.2.mul_right
  obtain ⟨C,h⟩ := s.exists_bound_of_continuous c
  have cp := (norm_nonneg _).trans (h 0)
  refine ⟨C,cp,fun μ => ?_⟩
  have pt (x : ℝ) : ‖g.val x‖ ≤ C * heatKernel 1 x := by
    have e := h x
    rw [norm_div,Real.norm_of_nonneg (heatKernel_nonneg _ _)] at e
    exact (div_le_iff₀ (heatKernel_pos zero_lt_one x)).mp e
  unfold moment
  rw [← Real.norm_eq_abs,← integral_const_mul]
  exact norm_integral_le_of_norm_le ((moment_int μ zero_lt_one).const_mul C) (ae_of_all _ pt)

/-- The exact extension property supplied by spectral: continuity on all
locally finite Y128 levels, agreement with F on finite states, compatibility. -/
def SpectralExtension (F : FM → ℝ) :=
  ∃ G : ∀ L, S L → ℝ,
    (∀ L (_ : 0 < L), let _ := levelMetric L; Continuous (G L)) ∧
      ∀ L : ℝ, ∀ a : Part L, G L (finite L a) = F a

theorem spectralExtension_of_extendsOn {F : FM → ℝ} {G : ∀ L, S L → ℝ}
    (h : ExtendsOn charts F G) : SpectralExtension F := ⟨G,h.1,h.2.1⟩

/-- On bounded Y128 states, F is uniformly small when Z tends to zero.
The finite tests are the actual compact smooth readings on the canonical
weighted-vague compactification. No total-mass bound is assumed. -/
theorem small_at_zero {F : FM → ℝ} (h0 : F 0 = 0) (hext : SpectralExtension F)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : FM, moment μ 128 ≤ A → moment μ 1 < δ → |F μ| < ε := by
  obtain ⟨G,hG⟩ := hext
  letI := levelMetric A
  letI := (vague_uniform_metric_transfer (vague_level_metric_equiv A)).1
  have cont : Continuous (G A) := hG.1 A hA
  obtain ⟨η,hη,close⟩ := (Metric.uniformContinuous_iff.mp (metric_heine_cantor cont)) ε hε
  obtain ⟨m,g,δ,hδ,small⟩ := compact_tests (smoothRead A)
    (smoothRead_cont (vague_level_metric_equiv A)) (smoothRead_sep A hA) hη
  choose C hC htest using fun i => compact_test_narrow (g i)
  let B := 1 + ∑ i : Fin m, C i
  have hB0 : 0 ≤ ∑ i : Fin m, C i := Finset.sum_nonneg fun i _ => hC i
  have hB : 0 < B := by unfold B; linarith
  have CB (i : Fin m) : C i ≤ B := by
    have e : C i ≤ ∑ j : Fin m, C j :=
      Finset.single_le_sum (f:=C) (fun j _ => hC j) (Finset.mem_univ i)
    unfold B
    linarith
  refine ⟨δ/B,div_pos hδ hB,fun μ hy hz => ?_⟩
  let u : Part A := ⟨μ,hy⟩
  let z : Part A := ⟨0,by change moment (0:FM) 128 ≤ A; rw [moment_zero]; exact hA.le⟩
  have d : dist (finite A u) (finite A z) < η := small _ _ fun i => by
    change |(∫ x, (g i).val x ∂(μ : Measure ℝ)) -
      ∫ x, (g i).val x ∂((0:FM) : Measure ℝ)| < δ
    change |(∫ x, (g i).val x ∂(μ : Measure ℝ)) - ∫ x, (g i).val x ∂(0 : Measure ℝ)| < δ
    simp only [integral_zero_measure,sub_zero]
    refine (htest i μ).trans_lt ?_
    have w := mul_le_mul_of_nonneg_right (CB i) (z_nonneg μ)
    have p' : B * moment μ 1 < δ := by
      simpa only [mul_comm] using (lt_div_iff₀ hB).mp hz
    exact w.trans_lt p'
  have e := close d
  rw [hG.2 A u,hG.2 A z,Real.dist_eq,show z.val = 0 from rfl,h0,sub_zero] at e
  exact e

def ratio (F : FM → ℝ) (μ : FM) := F μ / W μ

theorem ratio_bounds {F : FM → ℝ} (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    (μ : FM) : 0 ≤ ratio F μ ∧ ratio F μ ≤ 1 := by
  refine ⟨div_nonneg (hF μ).1 (W_nonneg μ),?_⟩
  by_cases hz : μ = 0
  · simp [ratio,hz,W_zero]
  exact (div_le_iff₀ (W_pos hz)).mpr (by simpa using (hF μ).2.trans (wide_le_W μ))

theorem ratio_y_small {F : FM → ℝ} (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    {μ : FM} (hn : μ ≠ 0) : ratio F μ ≤ moment μ 128 ^ (1/8:ℝ) := by
  have hy := y_pos hn
  have hw : auxiliary (1/8) 8 μ ≤ W μ := by
    unfold W
    linarith [wide_nonneg μ,auxiliary_nonneg (3/4) 8 μ,auxiliary_nonneg (1/4) 6 μ]
  apply (div_le_iff₀ (W_pos hn)).mpr
  calc
    F μ ≤ wide μ := (hF μ).2
    _ = moment μ 128 ^ (1/8:ℝ) * auxiliary (1/8) 8 μ := by
      unfold wide auxiliary
      rw [← mul_assoc,← Real.rpow_add hy]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hy.le _)

theorem ratio_y_large {F : FM → ℝ} (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    {μ : FM} (hn : μ ≠ 0) : ratio F μ ≤ moment μ 128 ^ (-(1/2):ℝ) := by
  have hy := y_pos hn
  have hw : auxiliary (3/4) 8 μ ≤ W μ := by
    unfold W
    linarith [wide_nonneg μ,auxiliary_nonneg (1/8) 8 μ,auxiliary_nonneg (1/4) 6 μ]
  apply (div_le_iff₀ (W_pos hn)).mpr
  calc
    F μ ≤ wide μ := (hF μ).2
    _ = moment μ 128 ^ (-(1/2):ℝ) * auxiliary (3/4) 8 μ := by
      unfold wide auxiliary
      rw [← mul_assoc,← Real.rpow_add hy]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hy.le _)

theorem ratio_z_large {F : FM → ℝ} (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    {μ : FM} (hn : μ ≠ 0) : ratio F μ ≤ (1+moment μ 1)^(-2:ℝ) := by
  have hy := y_pos hn
  have hz : 0 < 1+moment μ 1 := by linarith [z_nonneg μ]
  have hw : auxiliary (1/4) 6 μ ≤ W μ := by
    unfold W
    linarith [wide_nonneg μ,auxiliary_nonneg (1/8) 8 μ,auxiliary_nonneg (3/4) 8 μ]
  apply (div_le_iff₀ (W_pos hn)).mpr
  calc
    F μ ≤ wide μ := (hF μ).2
    _ = (1+moment μ 1)^(-2:ℝ) * auxiliary (1/4) 6 μ := by
      unfold wide auxiliary
      rw [mul_left_comm,← Real.rpow_add hz]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hz.le _)

/-- Original off-box estimate with precisely the four terms W. -/
theorem ratio_tail {F : FM → ℝ} (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    (h0 : F 0 = 0) (hext : SpectralExtension F)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ μ ∉ Kbox L, ratio F μ ≤ ε := by
  have hsmall : Tendsto (fun A : ℝ => A⁻¹ ^ (1/8:ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).rpow_const_nhds_zero (by norm_num)
  have hlarge : Tendsto (fun A : ℝ => A⁻¹ ^ (1/2:ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).rpow_const_nhds_zero (by norm_num)
  obtain ⟨A,hA,hs,hl⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((hsmall.eventually (gt_mem_nhds hε)).and (hlarge.eventually (gt_mem_nhds hε)))).exists
  have hAp : 0 < A := zero_lt_one.trans_le hA
  let c := A⁻¹ ^ (1/4:ℝ) * (2:ℝ)^(-8:ℝ)
  have hcp : 0 < c := by unfold c; positivity
  obtain ⟨δ,hδ,hsmallF⟩ := small_at_zero h0 hext hAp (mul_pos hε hcp)
  filter_upwards [eventually_ge_atTop A,(tendsto_inv_atTop_zero (𝕜:=ℝ)).eventually (gt_mem_nhds hδ)]
    with L hL hδL
  intro μ hμ
  by_cases hn : μ = 0
  · simp [ratio,hn,W_zero,hε.le]
  have hy := y_pos hn
  rcases le_total (moment μ 128) A⁻¹ with hlow|hlo
  · exact (ratio_y_small hF hn).trans ((Real.rpow_le_rpow hy.le hlow (by norm_num)).trans hs.le)
  rcases le_total A (moment μ 128) with hhigh|hhi
  · refine (ratio_y_large hF hn).trans ?_
    rw [Real.rpow_neg hy.le,← Real.inv_rpow hy.le]
    exact (Real.rpow_le_rpow (by positivity) (inv_anti₀ hAp hhigh) (by norm_num)).trans hl.le
  have hz : moment μ 1 < L⁻¹ := lt_of_not_ge fun e => hμ ⟨e,hhi.trans hL⟩
  have hz1 := hz.le.trans (inv_le_one_of_one_le₀ (hA.trans hL))
  have hbase : c ≤ wide μ := by
    unfold c wide
    refine mul_le_mul (Real.rpow_le_rpow (by positivity) hlo (by norm_num))
      (Real.rpow_le_rpow_of_nonpos (by linarith [z_nonneg μ] : 0 < 1+moment μ 1)
        (by linarith) (by norm_num)) (by positivity) (by positivity)
  apply (div_le_iff₀ (W_pos hn)).mpr
  exact (le_abs_self _).trans (((hsmallF μ hhi (hz.trans hδL)).le).trans
    (mul_le_mul_of_nonneg_left (hbase.trans (wide_le_W μ)) hε.le))

def epsilon (F : FM → ℝ) (L : ℝ) := ⨆ μ : {μ : FM // μ ∉ Kbox L}, ratio F μ.val

theorem epsilon_nonneg {F : FM → ℝ} (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ) (L : ℝ) :
    0 ≤ epsilon F L := Real.iSup_nonneg fun μ => (ratio_bounds hF μ.val).1

theorem epsilon_upper {F : FM → ℝ} (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ) (L : ℝ) :
    epsilon F L ≤ 1 := by
  unfold epsilon
  apply Real.iSup_le _ zero_le_one
  intro μ
  exact (ratio_bounds hF μ.val).2

theorem epsilon_mono {F : FM → ℝ} (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    {L M : ℝ} (hL : 0 < L) (hLM : L ≤ M) :
    epsilon F M ≤ epsilon F L := by
  apply Real.iSup_le _ (epsilon_nonneg hF L)
  intro μ
  let a : {μ : FM // μ ∉ Kbox L} := ⟨μ.val,fun ha => μ.property (Kbox_mono hL hLM ha)⟩
  exact le_ciSup (f:=fun ν : {μ : FM // μ ∉ Kbox L} => ratio F ν.val)
    ⟨1,forall_mem_range.mpr fun ν => (ratio_bounds hF ν.val).2⟩ a

theorem box_eigenfunction_tail (F : FM → ℝ) (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    (h0 : F 0 = 0) (hext : SpectralExtension F) :
    ∃ e : ℝ → ℝ, (∀ L, 0 ≤ e L) ∧ AntitoneOn e (Ioi 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ L μ, (Kbox L)ᶜ.indicator F μ ≤ e L * W μ := by
  refine ⟨epsilon F,epsilon_nonneg hF,fun L hL M _ hLM => epsilon_mono hF hL hLM,?_,?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [ratio_tail hF h0 hext (ε/2) (half_pos hε)] with L h
    have hu : epsilon F L ≤ ε/2 := by
      unfold epsilon
      apply Real.iSup_le _ (half_pos hε).le
      intro μ
      exact h μ.val μ.property
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (epsilon_nonneg hF L)]
    exact hu.trans_lt (half_lt_self hε)
  · intro L μ
    by_cases hμ : μ ∈ Kbox L
    · rw [indicator_of_notMem (show μ ∉ (Kbox L)ᶜ from fun h => h hμ)]
      exact mul_nonneg (epsilon_nonneg hF L) (W_nonneg μ)
    rw [indicator_of_mem (show μ ∈ (Kbox L)ᶜ from hμ)]
    by_cases hn : μ = 0
    · simp [hn,h0,W_zero]
    apply (div_le_iff₀ (W_pos hn)).mp
    exact le_ciSup (f:=fun ν : {μ : FM // μ ∉ Kbox L} => ratio F ν.val)
      ⟨1,forall_mem_range.mpr fun ν => (ratio_bounds hF ν.val).2⟩ ⟨μ,hμ⟩

#print axioms box_eigenfunction_tail
end Unified.DotTakeover.BoxTail
