import Unified.TailTransfer
import Unified.Theory11.Freeze

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {r : Ω → ℝ≥0} {I : ℝ≥0 → Ω → ℝ} {Y : Ω → Path D}

/-- A solution in relative time with no moment or localization hypothesis. -/
structure OnWindow (P : Model D) (N : MarkedPRM α μ F) (T : ℝ≥0) (M : ℝ)
    (a : Ω → State D) (X : Ω → Path D) : Prop where
  reg : Regular F a X
  eqn : ∀ i : ↥D, ∃ I, Compensated N (field P 0 T 0 M i X) I ∧
    (∀ ω, IsCadlag (fun u => I u ω)) ∧
    ∀ᵐ ω ∂μ, ∀ u ≤ T, I u ω = X ω u i - a ω i -
      ∫ v in Ioc 0 u, drift P (compensation α M) (X ω v) i ∂clock

open Unified.Tail

def exitTime (X : Ω → Path D) (T : ℝ≥0) (k : ℕ) :=
  Unified.Tail.hit (size (fun u ω => X ω u)) T (ENNReal.ofReal k)

theorem exit_stop [F.IsRightContinuous] (h : Regular F a X) (T : ℝ≥0) (k : ℕ) :
    IsStoppingTime F (fun ω => (exitTime X T k ω : WithTop ℝ≥0)) :=
  hit_stop (F := F) (X := size (fun u ω => X ω u))
    (fun u => by have hm := h.adapted u; let : MeasurableSpace Ω := F u; exact hm.eNorm)
    (detect_right fun ω t => ((h.paths ω).isRightContinuous t).eNorm) T _

omit m in
lemma before_exit {ω : Ω} {k : ℕ} (h : s < exitTime X T k ω) : ‖X ω s‖ ≤ k := by
  have he : ENNReal.ofReal ‖X ω s‖ ≤ ENNReal.ofReal k := by
    rw [ofReal_norm]
    exact before_hit s h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

omit m in
lemma exit_le (X : Ω → Path D) (T : ℝ≥0) (k : ℕ) (ω : Ω) : exitTime X T k ω ≤ T :=
  hit_le _ _ _ _

lemma exit_zero (h : Regular F a X) {ω : Ω} {k : ℕ} (hk : ¬ ‖a ω‖ ≤ k) (T : ℝ≥0) :
    exitTime X T k ω = 0 := by
  by_contra hn
  have he := before_exit (show 0 < exitTime X T k ω from pos_of_ne_zero hn)
  rw [h.starts] at he
  exact hk he

lemma exit_cover (h : Regular F a X) (ω : Ω) (T : ℝ≥0) :
    ∃ k : ℕ, ‖a ω‖ ≤ k ∧ exitTime X T k ω = T := by
  obtain ⟨B,hB⟩ := path_bounded (h.paths ω) (IsCadlag.const (c := (0 : State D))) T
  obtain ⟨k,hk⟩ := exists_nat_ge (Real.sqrt B)
  have hb (v : ℝ≥0) (hv : v ≤ T) : ‖X ω v‖ ≤ k := by
    apply le_trans _ hk
    apply Real.le_sqrt_of_sq_le
    simpa only [dist_zero_right] using hB (mem_image_of_mem _ (mem_Iic.mpr hv))
  refine ⟨k,by simpa only [h.starts] using hb 0 bot_le,le_antisymm (exit_le _ _ _ _) ?_⟩
  by_contra! hn
  obtain ⟨v,hv,he⟩ := (hit_lt (le_refl T)).mp hn
  apply he.not_ge
  unfold size
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hb v hv.le)

omit m in
lemma pre_exit {ω : Ω} {k : ℕ} (hx : IsCadlag (X ω))
    (hp : 0 < s) (hs : s ≤ exitTime X T k ω) :
    ‖pre (X ω) s‖ ≤ k := by
  have : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨_,hp⟩
  apply le_of_tendsto (hx.tendsto_nhdsLT_leftLim s).norm
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact before_exit ((show v < s from hv).trans_le hs)

def sectionPath (a : Ω → State D) (X : Ω → Path D) (T : ℝ≥0) (k : ℕ) (ω : Ω) : Path D :=
  if ‖a ω‖ ≤ k then fun u => X ω (min (exitTime X T k ω) u) else 0

lemma section_regular [F.IsRightContinuous] (h : Regular F a X) (T : ℝ≥0) (k : ℕ) :
    Regular F (localStart a k) (sectionPath a X T k) := by
  have ha : Measurable[F 0] a := by rw [← funext h.starts]; exact h.adapted 0
  refine ⟨?_,?_,?_⟩
  · intro u
    have hi : Measurable[F u] a := ha.mono (F.mono bot_le) le_rfl
    have hm := halt_adapted h.adapted h.paths (exit_stop h T k) u
    let : MeasurableSpace Ω := F u
    simp only [sectionPath,ite_apply,Pi.zero_apply]
    exact Measurable.ite (measurableSet_le hi.norm measurable_const) hm measurable_const
  · intro ω
    unfold sectionPath
    split
    · exact cadlag_min (h.paths ω) _
    · exact IsCadlag.const
  · intro ω
    by_cases hk : ‖a ω‖ ≤ k <;> simp [sectionPath,hk,h.starts,localStart]


theorem exit_regular_square [F.IsRightContinuous] (h : Regular F a X) (hM : 0 < M)
    (k : ℕ) (i : ↥D) :
    MemLp (stopped (fun ω => (exitTime X T k ω : WithTop ℝ≥0))
      (field P 0 T 0 M i X)) 2 (μ.prod (intensity α)) := by
  classical
  let σ := fun ω => (exitTime X T k ω : WithTop ℝ≥0)
  have hm := ((adapted_pred h.adapted h.paths P 0 M 0 T i).stopped
    (exit_stop h T k)).measurable
  obtain ⟨B,hb⟩ := P.lip
  have hi := (charge_integral α P B (show (0:ℝ≥0) ≤ T from bot_le) i hM.le
    (integrable_const (μ := μ) ((k:ℝ)^2))).1
  have hj := (charge_integral α P B (show (0:ℝ≥0) ≤ T from bot_le) i (le_refl 0)
    (integrable_const (μ := μ) ((k:ℝ)^2))).1
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (hi.add hj).mono' ((hm.pow_const 2).aestronglyMeasurable)
  filter_upwards with p
  let v := fun q : Point => if p ∈ untilSet σ then pre (X p.1) q.1 i else 0
  have hv : (v p.2)^2 ≤ (k:ℝ)^2 := by
    unfold v
    split
    · next hp =>
      have hh := (norm_le_pi_norm (pre (X p.1) p.2.1) i).trans
        (pre_exit (h.paths p.1) hp.1 (WithTop.coe_le_coe.mp hp.2))
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hh 2
    · simp
  have he := noise_square (s := 0) (t := T) P le_rfl le_rfl hM i hb v (fun _ => 0) p.2
    (sq_nonneg (k:ℝ)) (sq_nonneg (k:ℝ)) (fun _ => by simpa only [sub_zero] using hv) (fun _ => hv)
  have hz : noise P 0 T 0 M i (fun _ => 0) p.2 = 0 := by simp [noise,P.zero]
  have hg : noise P 0 T 0 M i v p.2 = stopped σ (field P 0 T 0 M i X) p := by
    by_cases hp : p ∈ untilSet σ <;> simp [v,noise,field,hp,P.zero,stopped]
  rw [hz,sub_zero,hg] at he
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact he

theorem exit_square [F.IsRightContinuous] (h : OnWindow P N T M a X) (hM : 0 < M)
    (k : ℕ) (i : ↥D) :
    MemLp (stopped (fun ω => (exitTime X T k ω : WithTop ℝ≥0))
      (field P 0 T 0 M i X)) 2 (μ.prod (intensity α)) :=
  exit_regular_square h.reg hM k i

omit m in
lemma drift_before_exit {ω : Ω} (c : ℝ) {K : ℝ≥0} (hk : LipschitzWith K (drift P c))
    (k : ℕ) (i : ↥D) :
    ‖∫ v in Ioc 0 (exitTime X T k ω), drift P c (X ω v) i ∂clock‖ ≤
      ((K:ℝ) * k) * T := by
  let r := exitTime X T k ω
  rw [(clock_pull _ _).1,intervalIntegral.integral_of_le (show (0:ℝ) ≤ r from r.val_nonneg),
    ← setIntegral_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := (0:ℝ)) (b := (r:ℝ)))]
  have hb : volume.real (Ioo (0:ℝ) r) ≤ (T:ℝ) := by
    simpa [Real.volume_real_Ioo,r.val_nonneg] using
      (show (r:ℝ) ≤ T from exit_le X T k ω)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (K:ℝ) * k))
  apply norm_setIntegral_le_of_norm_le_const (by finiteness)
  intro v hv
  have hu : v.toNNReal < r := by simpa only [Real.toNNReal_coe] using (Real.toNNReal_lt_toNNReal_iff_of_nonneg hv.1.le).mpr hv.2
  have hz : drift P c 0 = 0 := by ext; simp [drift,heat,ext0,P.zero]
  have he := hk.dist_le_mul (X ω v.toNNReal) 0
  rw [hz,dist_zero_right,dist_zero_right] at he
  exact (norm_le_pi_norm _ i).trans (he.trans (mul_le_mul_of_nonneg_left
    (before_exit hu) K.val_nonneg))



omit m in
lemma field_at_zero (P : Model D) (T : ℝ≥0) (M : ℝ) (i : ↥D) (X : Ω → Path D)
    (z : Ω × Point) (hz : z.2.1 = 0) : field P 0 T 0 M i X z = 0 := by
  simp [field,noise,hz]

variable [F.IsComplete μ] [F.IsRightContinuous]

/-- Only the predictable left state is bounded at the overshoot.
The value after the jump is controlled by the square integral itself. -/
theorem exit_envelope (h : OnWindow P N T M a X) (hM : 0 < M) (k : ℕ) :
    ∃ S, Covers μ (sectionPath a X T k) 0 T S := by
  choose J hj _ he using h.eqn
  let r := exitTime X T k
  have hs := exit_stop h.reg T k
  have hi (i) : Integrable (fun ω => J i (r ω) ω ^ 2) μ := by
    have hf := exit_square h hM k i
    have hv := (freeze_version (hj i) (field_at_zero _ _ _ _ _) hs hf T).trans
      (N.process_ae _ _ T)
    have ht := hv.symm.mono fun ω hw => congrArg (· ^ 2) hw
    simp only [fun ω => min_eq_left (exit_le X T k ω)] at ht
    exact (Lp.memLp _).integrable_sq.congr ht
  let U := fun ω => ∑ i, J i (r ω) ω ^ 2
  have hu : Integrable U μ := integrable_finsetSum _ (fun i _ => hi i)
  have un (ω) : 0 ≤ U ω := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  obtain ⟨K,hK⟩ := drift_lipschitz P (compensation α M)
  let B := ((K:ℝ) * k) * T
  let S := fun ω => 3 * (((k:ℝ)^2 + B^2) + U ω)
  have hn (ω) : 0 ≤ S ω := by have := un ω; unfold S; positivity
  refine ⟨S,((integrable_const _).add hu).const_mul 3,hn,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw u _
  simp only [Pi.zero_apply,dist_zero_right]
  by_cases ha : ‖a ω‖ ≤ k
  · simp only [sectionPath,ha,ite_true]
    rcases lt_or_ge u (r ω) with hh|hh
    · rw [min_eq_right hh.le]
      unfold S
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (before_exit hh) 2,un ω,sq_nonneg B]
    rw [min_eq_left hh]
    apply (Real.le_sqrt (norm_nonneg _) (hn ω)).mp
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hd := drift_before_exit (X := X) (T := T) (ω := ω) _ hK k i
    have hd' := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [Real.norm_eq_abs,sq_abs] at hd'
    have ha' := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (a ω) i).trans ha) 2
    rw [Real.norm_eq_abs,sq_abs] at ha'
    have hj' : J i (r ω) ω ^ 2 ≤ U ω := Finset.single_le_sum
      (f := fun j => J j (r ω) ω ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have he' := hw i (r ω) (exit_le X T k ω)
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    have alg (x y z : ℝ) : x^2 ≤ 3 * ((y^2+z^2)+(x-y-z)^2) := by
      nlinarith [sq_nonneg (y-z),sq_nonneg (y-(x-y-z)),sq_nonneg (z-(x-y-z))]
    rw [he'] at hj'
    exact (alg _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add ha' hd') hj') (by norm_num))
  · simpa [sectionPath,ha] using hn ω


end Unified.Theory11
