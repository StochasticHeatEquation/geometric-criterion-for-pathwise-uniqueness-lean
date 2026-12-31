import L08Compact.SignedStableWeak14
import L08Compact.SignedMildHilbert14
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {D : MarkedPRM α P F}
    {a : ℝ≥0 → Ω → ℝ → ℝ} {X Y : Paths.Process Ω} {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

open Unified.Clock in
theorem cutoff_tendsto (y : ℝ) : Tendsto (fun n : ℕ => test n y) atTop (𝓝 1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt |y|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (test_core (hN.le.trans (Nat.cast_le.mpr hn))).symm

open Unified.Clock in
theorem cutoff_bound (n : ℕ) (y : ℝ) : ‖test n y‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (test_nonneg n y)]
  exact bump.le_one

open Unified.Clock in
theorem cutoff_good (n : ℕ) : Good (fun z : ℝ≥0 × ℝ => test n z.2) :=
  ⟨(test_smooth n).1.continuous.measurable.comp measurable_snd,1,fun z => cutoff_bound n z.2⟩

open Unified.Clock in
theorem pair_cutoff (μ : FiniteMeasure ℝ) :
    Tendsto (fun n : ℕ => pair μ (test n)) atTop (𝓝 (pair μ fun _ => 1)) := by
  unfold pair
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (test_smooth n).1.continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (cutoff_bound n)) (ae_of_all _ cutoff_tendsto)

open Unified.Clock in
theorem drift_cutoff {Z : Paths.Process Ω} {ω : Ω} (hc : IsCadlag (fun t => Z t ω))
    {t : ℝ≥0} (ht : t ≤ 1) :
    Tendsto (fun n : ℕ => ∫ s in Ioc (0:ℝ) (t:ℝ), drift Z (test n) ω s) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := below_some_level hc 1
  obtain ⟨C,hC,hb⟩ := test_second_bound
  have hbound (n : ℕ) : ‖∫ s in Ioc (0:ℝ) (t:ℝ), drift Z (test n) ω s‖ ≤ C / ((n:ℝ)+1)^2 * L := by
    refine (norm_setIntegral_le_of_norm_le_const (C:=C / ((n:ℝ)+1)^2 * L) measure_Ioc_lt_top ?_).trans ?_
    · intro s hs
      exact (pairing_bound (hb n) _).trans (mul_le_mul_of_nonneg_left
        (hL _ ⟨bot_le,(Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht⟩).le (by positivity))
    · rw [Real.volume_real_Ioc_of_le t.coe_nonneg,sub_zero]
      exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast ht)
  have hz : Tendsto (fun n : ℕ => C / ((n:ℝ)+1)^2 * L) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h' := ((h.pow 2).const_mul C).mul_const (L:ℝ)
    convert h' using 1
    · ext n
      rw [div_pow,one_pow,div_eq_mul_inv,div_eq_mul_inv,one_mul]
    · simp
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) hbound hz)

open Unified.Clock in
theorem source_cutoff (S : Ω → FiniteMeasure (ℝ≥0 × ℝ)) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => sourceTest S (block 0 t (test n)) ω) atTop
      (𝓝 (sourceTest S (block 0 t (fun _ => 1)) ω)) := by
  apply source_limit S (B:=1) (fun n => (good_block 0 t (test_smooth n)).1) ?_ ?_ ω
  · intro n z
    exact (norm_indicator_le_norm_self _ _).trans (cutoff_bound n z.2)
  · intro z
    by_cases hz : z.1 ∈ Ioc 0 t
    · simpa only [block,indicator_of_mem hz] using cutoff_tendsto z.2
    · simp only [block,indicator_of_notMem hz]
      exact tendsto_const_nhds

/-- The simultaneous uniform-in-time subsequence is extracted directly from
the maximal stochastic dominated convergence estimate, not from independent
endpoint identities. -/
theorem uniform_subseq {f : ℕ → Test} {g : Test} {B : ℝ}
    {I : ℕ → ℝ≥0 → Ω → ℝ} {K : ℝ≥0 → Ω → ℝ}
    (p : Tail.Pred F a) (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞)
    (hI : ∀ n, Compensated D (testedMark a (f n)) (I n))
    (hK : Compensated D (testedMark a g) K)
    (hIc : ∀ n ω, IsCadlag (fun t => I n t ω))
    (hKc : ∀ ω, IsCadlag (fun t => K t ω))
    (hb : ∀ n z, ‖f n z‖ ≤ B)
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0),
      Tendsto (fun n => I (k n) t ω) atTop (𝓝 (K t ω)) := by
  let e (n : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun t : ℝ≥0 => |I n t ω - K t ω|) '' Icc 0 1)
  have hbd (n : ℕ) (ω : Ω) : BddAbove ((fun t : ℝ≥0 => |I n t ω - K t ω|) '' Icc 0 1) :=
    (isBounded_image_of_isCadlag_of_isCompact
      (((hIc n ω).sub (hKc ω)).continuous_comp continuous_abs)
      (isCompact_Icc (a:=(0:ℝ≥0)) (b:=1))).bddAbove
  have hle (n : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ 1) : |I n t ω - K t ω| ≤ e n ω :=
    le_csSup (hbd n ω) ⟨t,⟨bot_le,ht⟩,rfl⟩
  have hnon (n : ℕ) (ω : Ω) : 0 ≤ e n ω := (abs_nonneg _).trans (hle n ω 0 bot_le)
  have hmax (ε : ℝ) (he : 0 < ε) :
      Tendsto (fun n => P {ω | ∃ t ≤ (1:ℝ≥0), ε < |I n t ω - K t ω|}) atTop (𝓝 0) := by
    have hdom (n : ℕ) := (hI n).sub hK
    have hA (n : ℕ) := tested_bound a (hb n)
    have hB (z : Ω × Point) := le_of_tendsto (tested_limit a hl z).abs
      (Eventually.of_forall fun n => hA n z)
    exact IsIntegral.dominated_zero (J:=fun n => I n - K)
      (v:=fun n => testedMark a (f n) - testedMark a g)
      (D:=D) (fun n => (hdom n).isIntegral) (tested_dom p hf B)
      (fun n => (hdom n).predictable) (fun n z => cost_diff (hA n z) (hB z))
      (fun z => by simpa only [Pi.sub_apply,sub_self] using
        (tested_limit a hl z).sub (tendsto_const_nhds (x:= testedMark a g z))) 1 ε he
  have hprob : TendstoInMeasure P e atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hmax (ε/2) (half_pos he)) (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hw
    have he' : ε ≤ e n ω := by simpa [Real.dist_eq,abs_of_nonneg (hnon n ω)] using hw
    change ∃ t ≤ (1:ℝ≥0), ε/2 < |I n t ω - K t ω|
    by_contra! hn
    have hs : e n ω ≤ ε/2 := csSup_le
      ⟨_,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩ (by rintro _ ⟨t,ht,rfl⟩; exact hn t ht.2)
    linarith
  obtain ⟨k,hk,ha⟩ := hprob.exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [ha] with ω hw t ht
  rw [← tendsto_sub_nhds_zero_iff]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs]
    exact hle (k n) ω t ht) hw

open Unified.Clock in
theorem stable_mass (p : Tail.Pred F a)
    (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hw : WeakSigned D a X Y S) :
    ∃ K, Compensated D (testedMark a (fun _ => 1)) K ∧
      ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), pair (X t ω) (fun _ => 1) -
        pair (Y t ω) (fun _ => 1) = K t ω + sourceTest S (block 0 t (fun _ => 1)) ω := by
  obtain ⟨K,hK,_,hKc⟩ := tested_exists D p hf
    (f:=fun _ => 1) ⟨measurable_const,1,fun _ => by simp⟩
  choose I hI hm hIc using fun n => tested_exists D p hf (cutoff_good n)
  have hweak (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0),
      pair (X t ω) (test n) - pair (Y t ω) (test n) =
        1/2 * (∫ r in Ioc (0:ℝ) (t:ℝ), (drift X (test n) ω r - drift Y (test n) ω r)) +
          I n t ω + sourceTest S (block 0 t (test n)) ω := by
    obtain ⟨J,hJ,hJw⟩ := hw (test n) (test_smooth n)
    filter_upwards [hJw,hJ.unique (hI n)] with ω he heq t ht
    rw [he t ht,heq t]
  obtain ⟨k,hk,hu⟩ := uniform_subseq p hf hI hK hIc hKc
    (fun n z => cutoff_bound n z.2) (fun z => cutoff_tendsto z.2)
  refine ⟨K,hK,?_⟩
  filter_upwards [hc,hc',ae_all_iff.mpr hweak,hu] with ω hx hy hw' hu' t ht
  have hL := ((pair_cutoff (X t ω)).sub (pair_cutoff (Y t ω))).comp hk.tendsto_atTop
  have hD : Tendsto (fun n : ℕ => ∫ s in Ioc (0:ℝ) (t:ℝ),
      (drift X (test n) ω s - drift Y (test n) ω s)) atTop (𝓝 0) := by
    have hh := (drift_cutoff hx ht).sub (drift_cutoff hy ht)
    rw [sub_self] at hh
    apply hh.congr
    intro n
    rw [integral_sub (drift_integrable hx (test_smooth n) t)
      (drift_integrable hy (test_smooth n) t)]
  have hR := (((hD.comp hk.tendsto_atTop).const_mul (1/2:ℝ)).add (hu' t ht)).add
    ((source_cutoff S ω t).comp hk.tendsto_atTop)
  have he := tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun n => (hw' (k n) t ht).symm))
  simpa only [mul_zero,zero_add] using he

end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.stable_mass
