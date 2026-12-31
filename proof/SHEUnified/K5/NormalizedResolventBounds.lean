import Unified.Local17.NormalizedResolventBounds
import Unified.Local17.VariationCost
import Unified.Local17.BorelEquality

open MeasureTheory ProbabilityTheory Set Filter Unified.Local17 Unified.Local17.Physical
open scoped ENNReal Topology

noncomputable section
namespace SHEUnified.K5.Resolvent

/-- Extended suprema retain the distinction between an infinite norm and zero. -/
def vNorm (f : State → ℝ) : ℝ≥0∞ := ⨆ x, ENNReal.ofReal (|f x| / V x)

def denom (θ : ℝ) (μ ν : FM) : ℝ :=
  (1 + moment μ 128 + moment ν 128) ^ (1/2:ℝ) * moment (variation μ ν) 128 ^ θ

def semi (θ : ℝ) (f : State → ℝ) : ℝ≥0∞ :=
  ⨆ μ : FM, ⨆ ν : FM, ⨆ _ : μ ≠ ν, ENNReal.ofReal
    (|restoreZero 0 f μ - restoreZero 0 f ν| / denom θ μ ν)

theorem denom_pos (θ : ℝ) {μ ν : FM} (hne : μ ≠ ν) : 0 < denom θ μ ν := by
  have ne : variation μ ν ≠ 0 := by
    intro e
    have a := le_variation_add μ ν
    have b := le_variation_add ν μ
    rw [variation_symm ν μ] at b
    rw [e] at a b
    apply hne
    exact Subtype.ext (le_antisymm (by simpa using a) (by simpa using b))
  have nn (x : FM) : 0 ≤ moment x 128 := by
    by_cases h : x = 0
    · simp [h]
    exact (yp ⟨x,h⟩).le
  exact mul_pos (Real.rpow_pos_of_pos (by linarith [nn μ, nn ν]) _)
    (Real.rpow_pos_of_pos (yp ⟨variation μ ν,ne⟩) _)

theorem lift_state (μ : FM) : ∃ x, state x = μ := by
  by_cases e : μ = 0
  · exact ⟨none,e.symm⟩
  exact ⟨some ⟨μ,e⟩,rfl⟩

theorem at_state (f : State → ℝ) (x : Option State) :
    restoreZero 0 f (state x) = extZero f x := by
  cases x <;> simp [state,extZero]

theorem denom_state (θ : ℝ) (x y : Option State) :
    denom θ (state x) (state y) = modulus Y cost θ x y := by
  have e (z : Option State) : moment (state z) 128 = extZero Y z := by
    cases z <;> simp [state,extZero,Y]
  rw [denom,e,e]
  rfl

variable {f : State → ℝ} {θ S : ℝ}

theorem semi_iff (hs : 0 ≤ S) :
    semi θ f ≤ ENNReal.ofReal S ↔ Osc (modulus Y cost θ) f S := by
  simp only [semi, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hs]
  constructor
  · intro h x y
    rw [← at_state f x, ← at_state f y, ← denom_state]
    by_cases e : state x = state y
    · rw [e,sub_self,abs_zero]
      have a : 0 ≤ moment (state y) 128 := integral_nonneg fun _ => SheTheorem.heatKernel_nonneg _ _
      exact mul_nonneg hs (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (cost_nonneg y y) _))
    exact (div_le_iff₀ (denom_pos θ e)).mp (h _ _ e)
  · intro h μ ν ne
    obtain ⟨x,rfl⟩ := lift_state μ
    obtain ⟨y,rfl⟩ := lift_state ν
    apply (div_le_iff₀ (denom_pos θ ne)).mpr
    rw [at_state,at_state,denom_state]
    exact h x y

theorem v_pos (x : State) : 0 < V x := weight_pos yp zn (1/4) 8 x

theorem norm_iff (hs : 0 ≤ S) :
    vNorm f ≤ ENNReal.ofReal S ↔ ∀ x, |f x| ≤ S * V x := by
  simp only [vNorm,iSup_le_iff,ENNReal.ofReal_le_ofReal_iff hs,div_le_iff₀ (v_pos _)]

theorem has_norm (hf : vNorm f ≠ ∞) : HasWeightedNorm V f (vNorm f).toReal := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hf).mp
      (le_iSup (fun y => ENNReal.ofReal (|f y| / V y)) x)
  · intro c hc
    obtain ⟨x⟩ := inhabited_state
    have cp : 0 ≤ c := (div_nonneg (abs_nonneg (f x)) (v_pos x).le).trans (hc (mem_range_self x))
    exact (ENNReal.le_ofReal_iff_toReal_le hf cp).mp
      (iSup_le fun y => ENNReal.ofReal_le_ofReal (hc (mem_range_self y)))

variable {P : Kernel State State}

/-- Weak Borel tests with finite suprema. The signed kernel action is absolutely defined. -/
def Regularity (P : Kernel State State) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ f : State → ℝ,
    @Measurable State ℝ (borel State) inferInstance f →
    vNorm f + semi θ f < ∞ →
    (∀ x, Integrable f (P x)) →
    semi θ (act P f) ≤ ENNReal.ofReal ε * semi θ f + ENNReal.ofReal C * vNorm f

theorem signed_input (sub : ∀ x, P x univ ≤ 1) (iy : ∀ x, Integrable Y (P x))
    (mf : Measurable f) {N : ℝ} (b : ∀ x, |f x| ≤ N * V x) (x : State) :
    Integrable f (P x) := by
  have vi : Integrable V (P x) := integrable_weight my mz yp zn sub iy
    (show (1/4:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) 8 x
  exact (vi.const_mul N).mono' mf.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using b y)

theorem smoothing (sub : ∀ x, P x univ ≤ 1) (iy : ∀ x, Integrable Y (P x))
    (reg : Regularity P θ) : Smoothing P V (modulus Y cost θ) := by
  intro ε he
  obtain ⟨C,hC⟩ := reg ε he
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro f N S mf hn hs b osc
  have n := (norm_iff hn).mpr b
  have t := (semi_iff hs).mpr osc
  have fin := ENNReal.add_lt_top.mpr
    ⟨n.trans_lt ENNReal.ofReal_lt_top,t.trans_lt ENNReal.ofReal_lt_top⟩
  have c := le_max_right C 0
  apply (semi_iff (add_nonneg (mul_nonneg he.le hs) (mul_nonneg c hn))).mp
  rw [ENNReal.ofReal_add (mul_nonneg he.le hs) (mul_nonneg c hn),
    ENNReal.ofReal_mul he.le, ENNReal.ofReal_mul c]
  apply (hC f (weak_measurable_state mf) fin (signed_input sub iy mf b)).trans
  exact add_le_add (mul_le_mul le_rfl t bot_le bot_le)
    (mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left _ _)) n bot_le bot_le)

def positiveAct (P : Kernel State State) (f : State → ℝ) (x : State) :=
  ∫⁻ y, ENNReal.ofReal (f y) ∂P x

theorem from_positive {x : State} {B : ℝ} (mf : Measurable f) (nf : ∀ y, 0 ≤ f y)
    (hb : 0 ≤ B) (le : positiveAct P f x ≤ ENNReal.ofReal B) :
    Integrable f (P x) ∧ act P f x ≤ B := by
  have nn := ae_of_all (P x) nf
  have fin := (le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable mf.aestronglyMeasurable nn).mp fin,?_⟩
  rw [act,integral_eq_lintegral_of_nonneg_ae nn mf.aestronglyMeasurable]
  exact (ENNReal.le_ofReal_iff_toReal_le fin hb).mp le

variable {q M C η r l : ℝ}

def Drift (P : Kernel State State) (q M C : ℝ) : Prop :=
  ∀ u ∈ ({1/8,3/8} : Set ℝ), ∀ x,
    positiveAct P (auxWeight Y Z u) x ≤ ENNReal.ofReal
      (q * auxWeight Y Z u x + C * (box Y Z M).indicator (fun _ => (1:ℝ)) x)

def Mixed (P : Kernel State State) (C η : ℝ) : Prop :=
  ∀ x, positiveAct P Y x ≤ ENNReal.ofReal (C * Z x ^ (1-η) * Y x ^ η)

theorem mixed_input (hc : 0 < C) (h : Mixed P C η) (x : State) :
    Integrable Y (P x) ∧ act P Y x ≤ C * Z x ^ (1-η) * Y x ^ η :=
  from_positive my (fun y => (yp y).le)
    (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (zn x) _))
      (Real.rpow_nonneg (yp x).le _)) (h x)

theorem drift_input (hq : 0 ≤ q) (hc : 0 < C) (h : Drift P q M C)
    {u : ℝ} (hu : u ∈ ({1/8,3/8} : Set ℝ)) (x : State) :
    Integrable (auxWeight Y Z u) (P x) ∧ act P (auxWeight Y Z u) x ≤
      q * auxWeight Y Z u x + C * (box Y Z M).indicator (fun _ => (1:ℝ)) x :=
  from_positive (measurable_weight my mz u 12) (fun y => (weight_pos yp zn u 12 y).le)
    (add_nonneg (mul_nonneg hq (weight_pos yp zn u 12 x).le)
      (mul_nonneg hc.le (indicator_nonneg (fun _ _ => zero_le_one) _))) (h u hu x)

theorem j_nonneg (x : State) : 0 ≤ J x := (probe_bounds (zn x)).1

/-- The real iterations used in the series agree with nonnegative integration. -/
theorem iterate_input (sub : ∀ x, P x univ ≤ 1) (n : ℕ) (x : State) :
    Integrable ((act P)^[n] J) (P x) ∧
    ENNReal.ofReal ((act P)^[n+1] J x) = positiveAct P ((act P)^[n] J) x := by
  have hi : Integrable ((act P)^[n] J) (P x) := probe_iterable mz zn sub n x
  have nn := ae_of_all (P x) (iterate_nonneg (P := P) j_nonneg n)
  refine ⟨hi,?_⟩
  rw [Function.iterate_succ_apply', act,
    integral_eq_lintegral_of_nonneg_ae nn hi.aestronglyMeasurable]
  exact ENNReal.ofReal_toReal
    ((lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable nn).mpr hi)

/-- Each finite sum has a bound for each weight. No uniformity in N is needed here. -/
theorem partial_aux (sub : ∀ x, P x univ ≤ 1)
    (hq : 0 ≤ q) (hm : 0 < M) (hc : 0 < C) (h : Drift P q M C)
    (hl : 0 < l) {u : ℝ} (hu : u ∈ ({1/8,3/8} : Set ℝ)) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, sums P J l N x ≤ B * auxWeight Y Z u x := by
  have ui : u ∈ Icc (0:ℝ) 1 := by
    rcases (show u = 1/8 ∨ u = 3/8 from hu) with rfl|rfl <;> constructor <;> norm_num
  obtain ⟨c,cp,lb⟩ := weight_box_lower yp zn narrow_le hm ui.1 12
  obtain ⟨A,ap,ja⟩ := probe_le_aux yp zn narrow_le ui
  let W := auxWeight Y Z u
  have wp (x) : 0 < W x := weight_pos yp zn u 12 x
  have iw := drift_input hq hc h hu
  have pw (x) : act P W x ≤ (q + C/c) * W x := by
    rw [add_mul]
    apply (iw x).2.trans
    apply add_le_add le_rfl
    by_cases e : x ∈ box Y Z M
    · rw [indicator_of_mem e,mul_one]
      exact (div_mul_cancel₀ C cp.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (lb x e) (div_nonneg hc.le cp.le))
    rw [indicator_of_notMem e,mul_zero]
    exact mul_nonneg (div_nonneg hc.le cp.le) (wp x).le
  induction N with
  | zero => exact ⟨0, le_rfl, fun x => by simp [sums]⟩
  | succ n ih =>
    obtain ⟨B,bp,b⟩ := ih
    refine ⟨A + l⁻¹ * (B * (q+C/c)), by positivity, fun x => ?_⟩
    rw [sums_succ (J := J) (probe_iterable mz zn sub),add_mul,mul_assoc l⁻¹,mul_assoc B]
    refine add_le_add (ja x) (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hl.le))
    have nn (y) : 0 ≤ sums P J l n y := Finset.sum_nonneg fun i _ =>
      terms_nonneg j_nonneg hl i y
    have step := integral_mono_of_nonneg (ae_of_all (P x) nn)
      ((iw x).1.const_mul B) (ae_of_all _ b)
    rw [integral_const_mul] at step
    exact step.trans (mul_le_mul_of_nonneg_left (pw x) bp)

theorem partial_bound (sub : ∀ x, P x univ ≤ 1)
    (hq : 0 ≤ q) (hm : 0 < M) (hc : 0 < C) (h : Drift P q M C)
    (hl : 0 < l) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, sums P J l N x ≤ B * V x := by
  obtain ⟨a,ha,ba⟩ := partial_aux sub hq hm hc h hl (u := 1/8) (by simp) N
  obtain ⟨b,hb,bb⟩ := partial_aux sub hq hm hc h hl (u := 3/8) (by simp) N
  refine ⟨max a b,ha.trans (le_max_left _ _),fun x => ?_⟩
  have step (t u : ℝ) (ht : 0 ≤ t) (ht' : t ≤ max a b)
      (bd : sums P J l N x ≤ t * auxWeight Y Z u x)
      (e : Y x ^ (u-1/4) ≤ 1) : sums P J l N x ≤ max a b * V x := by
    have le : auxWeight Y Z u x ≤ V x :=
      (ratio_aux yp zn u x).trans (mul_le_of_le_one_left (v_pos x).le e)
    exact bd.trans ((mul_le_mul_of_nonneg_left le ht).trans
      (mul_le_mul_of_nonneg_right ht' (v_pos x).le))
  rcases le_total (Y x) 1 with e|e
  · exact step b (3/8) hb (le_max_right _ _) (bb x)
      (Real.rpow_le_one (yp x).le e (by norm_num))
  exact step a (1/8) ha (le_max_left _ _) (ba x)
    (Real.rpow_le_one_of_one_le_of_nonpos e (by norm_num))

def resolvent (P : Kernel State State) (l : ℝ) (x : State) : ℝ :=
  ∑' n, terms P J l n x

/-- The series converges in weighted norm. No separate bound on its sum is assumed. -/
def Converges (P : Kernel State State) (r : ℝ) : Prop :=
  ∀ l > r, Tendsto (fun N => vNorm (fun x => sums P J l N x - resolvent P l x))
    atTop (𝓝 0)

theorem convergence (cv : Converges P r) (hl : r < l) :
    WeightedLimit V (sums P J l) (resolvent P l) := by
  intro ε he
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (cv l hl) _ (ENNReal.ofReal_pos.mpr he)]
    with N hn
  exact (norm_iff he.le).mp hn

theorem series_sum (cv : Converges P r) (hl : r < l) (lp : 0 < l) (x : State) :
    HasSum (fun n => l⁻¹ ^ n * (act P)^[n] J x) (resolvent P l x) :=
  (hasSum_iff_tendsto_nat_of_nonneg (fun n => terms_nonneg (P := P) j_nonneg lp n x)
    _).mpr ((convergence cv hl).pointwise v_pos x)

theorem finite_norm (sub : ∀ x, P x univ ≤ 1)
    (hq : 0 ≤ q) (hr : q < r) (hm : 0 < M) (hc : 0 < C) (h : Drift P q M C)
    (cv : Converges P r) (hl : r < l) : vNorm (resolvent P l) ≠ ∞ := by
  have lp := (hq.trans_lt hr).trans hl
  obtain ⟨n,en⟩ := (convergence cv hl 1 zero_lt_one).exists
  obtain ⟨B,hb,b⟩ := partial_bound sub hq hm hc h lp n
  apply ne_of_lt
  refine lt_of_le_of_lt ((norm_iff (add_nonneg hb zero_le_one)).mpr ?_) ENNReal.ofReal_lt_top
  intro x
  have pos : 0 ≤ resolvent P l x :=
    tsum_nonneg (fun i => terms_nonneg j_nonneg lp i x)
  rw [abs_of_nonneg pos,add_mul,one_mul]
  have e := (neg_le_abs (sums P J l n x - resolvent P l x)).trans (en x)
  linarith only [b x,e]

def Index (P : Kernel State State) (r : ℝ) :=
  {l : ℝ // r < l ∧ 1 ≤ vNorm (resolvent P l)}

def fullNorm (P : Kernel State State) (l : ℝ) := (vNorm (resolvent P l)).toReal

def normalized (P : Kernel State State) (l : ℝ) :=
  Unified.Local17.normalize (fullNorm P l) (resolvent P l)

theorem admissible (sub : ∀ x, P x univ ≤ 1)
    (hq : 0 ≤ q) (hr : q < r) (hm : 0 < M) (hc : 0 < C) (h : Drift P q M C)
    (cv : Converges P r) (i : Index P r) :
    admissibleSum P Y Z r i.val (fullNorm P i.val) (resolvent P i.val) := by
  have fin := finite_norm sub hq hr hm hc h cv i.property.1
  exact ⟨i.property.1, ENNReal.toReal_one.symm.le.trans
    (ENNReal.toReal_mono fin i.property.2),has_norm fin,convergence cv i.property.1⟩

/-- The index set can be empty. Extended nonnegative suprema then give zero. -/
def tailSup (P : Kernel State State) (r L : ℝ) : ℝ≥0∞ :=
  ⨆ i : Index P r, ⨆ x : State, ⨆ _ : x ∉ box Y Z L,
    ENNReal.ofReal (normalized P i.val x / V x)

theorem tail_limit (dec : RelativeDecay Y Z (fun i : Index P r => normalized P i.val)) :
    Tendsto (tailSup P r) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  by_cases top : ε = ∞
  · exact .of_forall fun _ => top ▸ le_top
  filter_upwards [dec ε.toReal (ENNReal.toReal_pos he.ne' top)] with L hL
  exact iSup_le fun i => iSup_le fun x => iSup_le fun hx =>
    (ENNReal.ofReal_le_iff_le_toReal top).mpr ((div_le_iff₀ (v_pos x)).mpr (hL i x hx))

theorem zero_and_positive (lp : 0 < l) :
    restoreZero 0 (normalized P l) 0 = 0 ∧ ∀ x, 0 ≤ normalized P l x := by
  refine ⟨restoreZero_zero _,fun x => div_nonneg ?_ ENNReal.toReal_nonneg⟩
  exact tsum_nonneg (fun i => terms_nonneg j_nonneg lp i x)

/-- The default sigma algebra of the nonzero states is the weak Borel one. -/
theorem kernel_borel (P : Kernel State State) (A : Set State)
    (ha : @MeasurableSet State (borel State) A) :
    @Measurable State ℝ≥0∞ (borel State) inferInstance (fun x => P x A) := by
  rw [← state_eq_weak] at ha ⊢
  exact P.measurable_coe ha

/-- Uniform bounds for the whole set of parameters, for an arbitrary sub-Markov
kernel on nonzero finite measures. The seminorm uses all finite measures. -/
theorem normalized_resolvent_bounds (P : Kernel State State) (sub : ∀ x, P x univ ≤ 1)
    (hq : 0 ≤ q) (hr : q < r) (hm : 0 < M) (hc : 0 < C)
    (he : η ∈ Ioo (0:ℝ) 1) (ht : θ ∈ Ioo (0:ℝ) 1)
    (cv : Converges P r) (drift : Drift P q M C)
    (smooth : Regularity P θ) (mix : Mixed P C η) :
    (∃ S : ℝ, 0 ≤ S ∧ ∀ l > r, 1 ≤ vNorm (resolvent P l) →
      semi θ (normalized P l) ≤ ENNReal.ofReal S) ∧
    Tendsto (tailSup P r) atTop (𝓝 0) ∧
    (∀ l > r, restoreZero 0 (normalized P l) 0 = 0 ∧
      ∀ x, 0 ≤ normalized P l x) ∧
    RelativeDecay Y Z (fun i : Index P r => normalized P i.val) := by
  have off : ∀ u ∈ ({1/8,3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act P (auxWeight Y Z u) x ≤ q * auxWeight Y Z u x := by
    intro u hu x hx
    simpa only [indicator_of_notMem hx,mul_zero,add_zero] using
      (drift_input hq hc drift hu x).2
  have ym := mixed_input hc mix
  obtain ⟨⟨S,sp,osc⟩,dec⟩ := Unified.Local17.normalized_resolvent_bounds
    (l := fun i : Index P r => i.val) (D := fun i => fullNorm P i.val)
    (h := fun i => resolvent P i.val) my mz yp zp narrow_le ht cost_nonneg cost_controls
    sub hq hr hm (smoothing sub (fun x => (ym x).1) smooth) off hc he (fun x => (ym x).1) (fun x => (ym x).2)
    (admissible sub hq hr hm hc drift cv)
  refine ⟨⟨S,sp,?_⟩,tail_limit dec,fun l hl => zero_and_positive ((hq.trans_lt hr).trans hl),dec⟩
  intro l hl hn
  exact (semi_iff sp).mpr (osc ⟨l,hl,hn⟩).1

end SHEUnified.K5.Resolvent
