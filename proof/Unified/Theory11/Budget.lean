import Unified.Theory11.Step

noncomputable section
open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {D : Finset ℤ} {P : Model D}
    {N : MarkedPRM α μ F} {X Y : Ω → Path D} {τ : Ω → WithTop ℝ≥0}
    {s t T : ℝ≥0} {δ ε M : ℝ} {K B : ℝ≥0}

def Covers (μ : Measure Ω) (X Y : Ω → Path D) (t : ℝ≥0) (A : Ω → ℝ) :=
  Integrable A μ ∧ (∀ ω, 0 ≤ A ω) ∧
    ∀ᵐ ω ∂μ, ∀ u ≤ t, dist (X ω u) (Y ω u)^2 ≤ A ω

def Budget (μ : Measure Ω) (X Y : Ω → Path D) (t : ℝ≥0) (a : ℝ) :=
  ∃ A, Covers μ X Y t A ∧ (∫ ω, A ω ∂μ) ≤ a

omit [IsProbabilityMeasure μ] in
lemma left_control {R S : Ω → ℝ} (hx : ∀ᵐ ω ∂μ, IsCadlag (X ω) ∧ IsCadlag (Y ω))
    (ht : t ≤ T) (i : ↥D) (hR : Covers μ X Y t R) (hS : Covers μ X 0 T S) :
    ∀ᵐ ω ∂μ, 0 ≤ R ω ∧ 0 ≤ S ω ∧ ∀ u ∈ Ioc s t,
      (pre (X ω) u i - pre (Y ω) u i)^2 ≤ R ω ∧ (pre (X ω) u i)^2 ≤ S ω := by
  filter_upwards [hx,hR.2.2,hS.2.2] with ω hw hr hs
  refine ⟨hR.2.1 ω,hS.2.1 ω,?_⟩
  intro u hu
  have hp : 0 < u := lt_of_le_of_lt bot_le hu.1
  refine ⟨pre_sq hw.1 hw.2 hp hu.2 hr i, ?_⟩
  have h := pre_sq hw.1 (IsCadlag.const (c := (0 : State D))) hp (hu.2.trans ht) hs i
  have h0 : Function.leftLim (fun _ : ℝ≥0 => (0 : State D)) u = 0 :=
    (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => (0 : State D)) (Iic u) u).leftLim_eq
  simpa [pre,h0] using h

lemma absorb_mean {a r d b e S L : ℝ} (hr : 0 ≤ r)
    (hs : 24 * L * (d * b) ≤ 1/2)
    (h : r ≤ 6 * (a + L * (4 * (d*b*r + d*e*S)))) :
    r ≤ 12*a + 48 * L * (d*e*S) := by
  linarith [mul_le_mul_of_nonneg_right hs hr]

/-- Construct a new integrable envelope from the martingale, then use that
same envelope in the isometry. No L² maximal hypothesis on the pair. -/
theorem step_budget (pair : Coupled P N δ ε M T τ X Y)
    (hd : 0 ≤ δ) (he : δ ≤ ε) (hM : ε < M)
    (hb : LipschitzWith B P.b) (hk : LipschitzWith K (drift P (compensation α M)))
    (hs : s ≤ t) (ht : t ≤ T)
    (h1 : 3 * ((K:ℝ) * ((t:ℝ) - s))^2 ≤ 1/2)
    (h2 : 24 * (D.card : ℝ) * (((t:ℝ) - s) * rate α P B M) ≤ 1/2)
    {A S : Ω → ℝ} (hA : Covers μ X Y s A) (hS : Covers μ X 0 T S) :
    Budget μ X Y t (12 * (∫ ω, A ω ∂μ) +
      48 * (D.card : ℝ) * (((t:ℝ)-s) * rate α P B ε * ∫ ω, S ω ∂μ)) := by
  choose hp hg Z hc hz heq using pair.equation s t hs ht
  choose E hi hn hu hm using (fun i => stopped_maximal F N (hp i) (hg i) pair.stop
    (hc i) (hz i) t)
  let U := fun ω => ∑ i, E i ω
  let R := fun ω => 6 * (A ω + U ω)
  have ui : Integrable U μ := integrable_finsetSum _ (fun i _ => hi i)
  have un (ω) : 0 ≤ U ω := Finset.sum_nonneg (fun i _ => hn i ω)
  have hR : Covers μ X Y t R := by
    refine ⟨(hA.1.add ui).const_mul 6,fun ω => mul_nonneg (by norm_num)
      (add_nonneg (hA.2.1 ω) (un ω)), ?_⟩
    filter_upwards [pair.paths,hA.2.2,ae_all_iff.mpr hu,ae_all_iff.mpr heq] with ω hw ha hZ hEq
    apply path_absorb hk hs h1 (path_bounded hw.1 hw.2 t) (τ ω) (hA.2.1 ω) (un ω) ha
    intro i u h
    have hv := hZ i u h.2
    rw [hEq i u h] at hv
    exact hv.trans (Finset.single_le_sum (f := fun j => E j ω)
      (fun j _ => hn j ω) (Finset.mem_univ i))
  refine ⟨R,hR,?_⟩
  let d := (t:ℝ) - s
  let Q := 4 * (d * rate α P B M * (∫ ω, R ω ∂μ) + d * rate α P B ε * ∫ ω, S ω ∂μ)
  have hcost (i : ↥D) : (∫ ω, E i ω ∂μ) ≤ Q := by
    refine (hm i).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (setIntegral_le_integral (hg i).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans
      (gap_budget P α hb hs hd he hM i hR.1 hS.1 (left_control pair.paths ht i hR hS) (hg i))
  have hsum : (∫ ω, U ω ∂μ) ≤ (D.card:ℝ) * Q := by
    unfold U
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcost i)).trans_eq (by simp)
  apply absorb_mean (integral_nonneg hR.2.1) h2
  have hr : (∫ ω, R ω ∂μ) = 6 * ((∫ ω, A ω ∂μ) + ∫ ω, U ω ∂μ) := by
    unfold R
    rw [integral_const_mul,integral_add hA.1 ui]
  exact hr.le.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) (by norm_num))

#print axioms step_budget
omit [IsProbabilityMeasure μ] in
lemma budget_mono {a b : ℝ} (ha : Budget μ X Y t a) (hab : a ≤ b) : Budget μ X Y t b := by
  obtain ⟨A,hA,h⟩ := ha
  exact ⟨A,hA,h.trans hab⟩

lemma small_step (K : ℝ≥0) (L b : ℝ) :
    ∃ h : ℝ, 0 < h ∧ ∀ d ∈ Icc 0 h,
      3 * ((K:ℝ) * d)^2 ≤ 1/2 ∧ 24 * L * (d * b) ≤ 1/2 := by
  have h1 : ∀ᶠ d in 𝓝 (0:ℝ), 3 * ((K:ℝ) * d)^2 < 1/2 :=
    (show ContinuousAt (fun d : ℝ => 3 * ((K:ℝ) * d)^2) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ d in 𝓝 (0:ℝ), 24 * L * (d * b) < 1/2 :=
    (show ContinuousAt (fun d : ℝ => 24 * L * (d * b)) 0 by fun_prop).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (h1.and h2)
  refine ⟨r/2,by positivity,fun d hd => ?_⟩
  have h := hsub (show d ∈ Metric.ball (0:ℝ) r by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hd.1]; linarith [hd.2])
  exact ⟨le_of_lt h.1, le_of_lt h.2⟩

/-- The same mesh and amplification factor work at every lower cutoff. -/
theorem global_budget (P : Model D) (N : MarkedPRM α μ F) (T : ℝ≥0) (M : ℝ)
    {B : ℝ≥0} (hb : LipschitzWith B P.b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {δ ε : ℝ} {τ : Ω → WithTop ℝ≥0} {X Y : Ω → Path D},
      Coupled P N δ ε M T τ X Y → 0 ≤ δ → δ ≤ ε → ε < M →
      ∀ a b : ℝ, Budget μ X Y 0 a → Budget μ X 0 T b →
      Budget μ X Y T (L * (a + 48 * D.card * ((T:ℝ) * rate α P B ε * b))) := by
  obtain ⟨K,hk⟩ := drift_lipschitz P (compensation α M)
  obtain ⟨h,hh,hsmall⟩ := small_step K D.card (rate α P B M)
  obtain ⟨n,hn⟩ := exists_nat_gt ((T:ℝ)/h)
  refine ⟨13^n, by positivity, ?_⟩
  intro δ ε τ X Y pair hd he hM a b ha hsize
  obtain ⟨S,hS,hb'⟩ := hsize
  have b0 := (integral_nonneg hS.2.1).trans hb'
  have a0 : 0 ≤ a := by
    obtain ⟨A,hA,h⟩ := ha
    exact (integral_nonneg hA.2.1).trans h
  let Q := 48 * (D.card:ℝ) * ((T:ℝ) * rate α P B ε * b)
  have he0 := rate_nonneg α P B ε
  have hq : 0 ≤ Q := by unfold Q; positivity
  suffices H : ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ T → (t:ℝ) ≤ k * h →
      Budget μ X Y t (13^k * (a+Q)) from
    H n T le_rfl ((div_lt_iff₀ hh).mp hn).le
  intro k
  induction k with
  | zero =>
    intro t _ ht
    simp at ht
    have ht' : t = 0 := le_antisymm (by exact_mod_cast ht) bot_le
    subst t
    exact budget_mono ha (by simpa using hq)
  | succ k ih =>
    intro t ht hlen
    let s := ((t:ℝ)-h).toNNReal
    have hs : (s:ℝ) = max ((t:ℝ)-h) 0 := Real.coe_toNNReal' _
    have hst : s ≤ t := by
      change (s:ℝ) ≤ (t:ℝ)
      rw [hs]
      exact max_le (by linarith) t.val_nonneg
    have hsk : (s:ℝ) ≤ k*h := by
      rw [hs]
      push_cast at hlen
      exact max_le (by linarith) (by positivity)
    obtain ⟨A,hA,hprev⟩ := ih s (hst.trans ht) hsk
    have hds : 0 ≤ (t:ℝ) - s := sub_nonneg.mpr hst
    obtain ⟨h1,h2⟩ := hsmall _ ⟨hds,by linarith [le_max_left ((t:ℝ)-h) 0]⟩
    apply budget_mono (step_budget pair hd he hM hb hk hst ht h1 h2 hA hS)
    have hnew : 48 * (D.card:ℝ) * (((t:ℝ)-s) * rate α P B ε * ∫ ω, S ω ∂μ) ≤ Q := by
      have hdt : (t:ℝ) - s ≤ (T:ℝ) := (sub_le_self _ s.val_nonneg).trans ht
      have hsn := integral_nonneg (μ := μ) hS.2.1
      unfold Q
      gcongr
    have hk1 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 13) (n := k)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right hk1 (add_nonneg a0 hq)]
#print axioms global_budget

end Unified.Theory11
