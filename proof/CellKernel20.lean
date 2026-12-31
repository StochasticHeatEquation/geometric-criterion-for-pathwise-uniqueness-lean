import Unified.RenewLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open MeasureTheory Set Filter TopologicalSpace Metric
open scoped NNReal Topology
noncomputable section
namespace SHEUnified.G20Cells

abbrev Trace := ℝ≥0 → ℝ
abbrev TM := ℝ≥0 × ℝ
def radius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
lemma radius_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
def probe (u : ℝ≥0) (n : ℕ) := min u (denseSeq ℝ≥0 n)
def dj (x : Trace) (t : ℝ≥0) := x t - Function.leftLim x t

/-- The right endpoint u is observable even if it is not in the dense sequence. -/
def seen (u : ℝ≥0) (C : Set TM) (x : Trace) : Prop :=
  ∀ n : ℕ, ∃ r s : ℕ, (probe u r < probe u s ∧ dist (probe u r) (probe u s) < radius n) ∧
    (probe u s, x (probe u s) - x (probe u r)) ∈ thickening (radius n) C

lemma seen_meas (u : ℝ≥0) (C : Set TM) : MeasurableSet {x | seen u C x} := by
  unfold seen
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro r
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  rw [ofPred_and]
  refine (MeasurableSet.const _).inter ?_
  have hm : Measurable (fun x : Trace => (probe u s, x (probe u s) - x (probe u r))) :=
    measurable_const.prodMk ((measurable_pi_apply _).sub (measurable_pi_apply _))
  exact hm isOpen_thickening.measurableSet

lemma seen_congr {u : ℝ≥0} {C : Set TM} {x y : Trace} (h : EqOn x y (Iic u)) :
    seen u C x ↔ seen u C y := by
  have he (n) : x (probe u n) = y (probe u n) := h (show probe u n ≤ u from min_le_left u (denseSeq ℝ≥0 n))
  simp only [seen, he]

lemma approach {u t : ℝ≥0} (ht : t ∈ Ioc 0 u) :
    ∃ r s : ℕ → ℕ, Tendsto (probe u ∘ r) atTop (𝓝[<] t) ∧
      Tendsto (probe u ∘ s) atTop (𝓝[≥] t) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht.1⟩
  have pick (V : Set ℝ≥0) (ho : IsOpen V) [hV : (𝓝[V] t).NeBot] :
      ∃ f : ℕ → ℕ, Tendsto (denseSeq ℝ≥0 ∘ f) atTop (𝓝[V] t) := by
    have h (n : ℕ) : ∃ k, denseSeq ℝ≥0 k ∈ V ∩ ball t (radius n) :=
      (denseRange_denseSeq _).exists_mem_open (ho.inter isOpen_ball)
        (Filter.nonempty_of_mem (f := 𝓝[V] t) (inter_mem_nhdsWithin _ (ball_mem_nhds _ (radius_pos n))))
    choose f hf using h
    refine ⟨f,tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,
      Eventually.of_forall fun n => (hf n).1⟩⟩
    intro ε hε
    filter_upwards [radius_zero.eventually (gt_mem_nhds hε)] with n hn
    exact (mem_ball.mp (hf n).2).trans hn
  obtain ⟨r,hr⟩ := pick (Iio t) isOpen_Iio
  obtain ⟨s,hs⟩ := pick (Ioi t) isOpen_Ioi
  obtain ⟨hr',hr''⟩ := tendsto_nhdsWithin_iff.mp hr
  obtain ⟨hs',hs''⟩ := tendsto_nhdsWithin_iff.mp hs
  have hm {f : ℕ → ℕ} (hf : Tendsto (denseSeq ℝ≥0 ∘ f) atTop (𝓝 t)) :
      Tendsto (probe u ∘ f) atTop (𝓝 t) := by
    have h := (tendsto_const_nhds (x := u)).min hf
    rw [min_eq_right ht.2] at h
    exact h
  refine ⟨r,s,tendsto_nhdsWithin_iff.mpr ⟨hm hr',?_⟩,
    tendsto_nhdsWithin_iff.mpr ⟨hm hs',?_⟩⟩
  · exact hr''.mono fun n hn => lt_of_le_of_lt (min_le_right u _) hn
  · exact hs''.mono fun n hn => le_min ht.2 (le_of_lt hn)

theorem seen_of_jump {u t : ℝ≥0} {C : Set TM} {x : Trace} (hx : IsCadlag x)
    (ht : t ∈ Ioc 0 u) (hc : (t,dj x t) ∈ C) : seen u C x := by
  obtain ⟨r,s,hr,hs⟩ := approach ht
  have hl := (hx.tendsto_nhdsLT_leftLim t).comp hr
  have hp := ((isRightContinuous_iff_continuousWithinAt_Ici.mp hx.isRightContinuous t).tendsto).comp hs
  obtain ⟨hr',hr''⟩ := tendsto_nhdsWithin_iff.mp hr
  obtain ⟨hs',hs''⟩ := tendsto_nhdsWithin_iff.mp hs
  have h := hs'.prodMk_nhds (hp.sub hl)
  intro n
  obtain ⟨k,h1,h2,h3,h4⟩ := (hr''.and (hs''.and (((hr'.dist hs').eventually
    (gt_mem_nhds (by simpa using radius_pos n : dist t t < radius n))).and
    (Metric.tendsto_nhds.mp h _ (radius_pos n))))).exists
  exact ⟨r k,s k,⟨lt_of_lt_of_le h1 h2,h3⟩,mem_thickening_iff.mpr ⟨_,hc,h4⟩⟩

lemma split_seq (p : ℕ → Prop) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ((∀ n, p (φ n)) ∨ (∀ n, ¬ p (φ n))) := by
  by_cases h : ∃ᶠ n in atTop, p n
  · choose φ hp hq using frequently_atTop.mp h
    exact ⟨φ,tendsto_atTop_mono hp tendsto_id,Or.inl hq⟩
  · obtain ⟨k,hk⟩ := eventually_atTop.mp (not_frequently.mp h)
    exact ⟨fun n => max n k,tendsto_atTop_mono (fun n => le_max_left n k) tendsto_id,
      Or.inr fun n => hk _ (le_max_right n k)⟩

lemma limit_in {C : Set TM} (hc : IsClosed C) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) {z : ℕ → TM} {q : TM}
    (hz : Tendsto z atTop (𝓝 q))
    (h : ∀ n, z n ∈ thickening (radius (k n)) C) : q ∈ C := by
  choose w hw he using fun n => mem_thickening_iff.mp (h n)
  have hd : Tendsto (fun n => dist (z n) (w n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (radius_zero.comp hk)
      (fun _ => dist_nonneg) (fun n => (he n).le)
  exact hc.mem_of_tendsto (hz.congr_dist hd) (Eventually.of_forall hw)

/-- Compactness identifies the common limiting endpoint. On a subsequence,
both observations are on one side or they straddle that endpoint. -/
theorem jump_of_seen {u : ℝ≥0} {C : Set TM} {x : Trace} (hx : IsCadlag x)
    (hc : IsClosed C) (hn : ∀ t, (t,0) ∉ C) (h : seen u C x) :
    ∃ t ∈ Ioc 0 u, (t,dj x t) ∈ C := by
  choose r s hr hs using h
  let a := probe u ∘ r
  let b := probe u ∘ s
  have hab (n) : a n < b n := (hr n).1
  have hd : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds radius_zero
      (fun _ => dist_nonneg) (fun n => (hr n).2.le)
  have hb (n) : a n ∈ Icc 0 u := ⟨bot_le,min_le_left u (denseSeq ℝ≥0 (r n))⟩
  obtain ⟨t,ht,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hb
  have hb' : Tendsto (b ∘ φ) atTop (𝓝 t) := ha.congr_dist (hd.comp hφ.tendsto_atTop)
  have result {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop)
      {v w : ℝ} (hv : Tendsto (x ∘ a ∘ φ ∘ ψ) atTop (𝓝 v))
      (hw : Tendsto (x ∘ b ∘ φ ∘ ψ) atTop (𝓝 w)) : (t,w-v) ∈ C := by
    exact limit_in hc (hφ.tendsto_atTop.comp hψ)
      ((hb'.comp hψ).prodMk_nhds (hw.sub hv)) (fun n => hs (φ (ψ n)))
  have hl := hx.tendsto_nhdsLT_leftLim t
  have hp := (isRightContinuous_iff_continuousWithinAt_Ici.mp hx.isRightContinuous t).tendsto
  obtain ⟨ι,hι,hι'|hι'⟩ := split_seq (fun n => b (φ n) < t)
  · have hh := result hι
      (hl.comp (tendsto_nhdsWithin_iff.mpr ⟨ha.comp hι,
        Eventually.of_forall fun n => (hab _).trans (hι' n)⟩))
      (hl.comp (tendsto_nhdsWithin_iff.mpr ⟨hb'.comp hι,Eventually.of_forall hι'⟩))
    rw [sub_self] at hh
    exact (hn _ hh).elim
  obtain ⟨κ,hκ,hκ'|hκ'⟩ := split_seq (fun n => a (φ (ι n)) < t)
  · refine ⟨t,⟨lt_of_le_of_lt bot_le (hκ' 0),ht.2⟩,?_⟩
    exact result (hι.comp hκ)
      (hl.comp (tendsto_nhdsWithin_iff.mpr ⟨ha.comp (hι.comp hκ),Eventually.of_forall hκ'⟩))
      (hp.comp (tendsto_nhdsWithin_iff.mpr ⟨hb'.comp (hι.comp hκ),
        Eventually.of_forall fun n => le_of_not_gt (hι' (κ n))⟩))
  · have hh := result (hι.comp hκ)
      (hp.comp (tendsto_nhdsWithin_iff.mpr ⟨ha.comp (hι.comp hκ),
        Eventually.of_forall fun n => le_of_not_gt (hκ' n)⟩))
      (hp.comp (tendsto_nhdsWithin_iff.mpr ⟨hb'.comp (hι.comp hκ),
        Eventually.of_forall fun n => le_of_not_gt (hι' (κ n))⟩))
    rw [sub_self] at hh
    exact (hn _ hh).elim

def closedPart (V : Set TM) (M : ℝ) (k : ℕ) : Set TM :=
  (thickening (radius k) Vᶜ)ᶜ ∩ {q | q.2 ≤ M}

def detect (u : ℝ≥0) (V : Set TM) (M : ℝ) (x : Trace) :=
  ∃ k, seen u (closedPart V M k) x

lemma closedPart_sub {V : Set TM} {M : ℝ} {k : ℕ} : closedPart V M k ⊆ V := by
  intro p hp
  by_contra he
  exact hp.1 (mem_thickening_iff.mpr ⟨p,he,by simpa using radius_pos k⟩)

lemma detect_meas (u : ℝ≥0) (V : Set TM) (M : ℝ) : MeasurableSet {x | detect u V M x} := by
  unfold detect
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun k => seen_meas _ _

lemma detect_congr {u : ℝ≥0} {V : Set TM} {M : ℝ} {x y : Trace} (h : EqOn x y (Iic u)) :
    detect u V M x ↔ detect u V M y :=
  exists_congr fun _ => seen_congr h

/-- A Borel test for jumps in an open set with a possibly attained upper cap. -/
theorem detect_iff {u : ℝ≥0} {x : Trace} {V : Set TM} {M : ℝ}
    (hx : IsCadlag x) (ho : IsOpen V) (hn : ∀ t, (t,0) ∉ V) :
    detect u V M x ↔ ∃ t ∈ Ioc 0 u, (t,dj x t) ∈ V ∧ dj x t ≤ M := by
  constructor
  · rintro ⟨k,hk⟩
    have hc : IsClosed (closedPart V M k) :=
      isOpen_thickening.isClosed_compl.inter (isClosed_le continuous_snd continuous_const)
    obtain ⟨t,ht,hh⟩ := jump_of_seen hx hc (fun t h => hn t (closedPart_sub h)) hk
    exact ⟨t,ht,closedPart_sub hh,hh.2⟩
  · rintro ⟨t,ht,hv,hm⟩
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ho _ hv
    obtain ⟨k,hk⟩ := (radius_zero.eventually (gt_mem_nhds hδ)).exists
    refine ⟨k,seen_of_jump hx ht ⟨?_,hm⟩⟩
    intro h
    obtain ⟨p,hp,hd⟩ := mem_thickening_iff.mp h
    exact hp (hb (mem_ball.mpr ((dist_comm _ _).trans_lt (hd.trans hk))))

def increment (x : Trace) (s t : ℝ≥0) := x (s+t) - x s

lemma increment_cadlag {x : Trace} (hx : IsCadlag x) (s : ℝ≥0) :
    IsCadlag (increment x s) := by
  have hc : IsCadlag (fun t => x (s+t)) := by
    constructor
    · intro t
      refine (hx.isRightContinuous (s+t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩)
      filter_upwards [self_mem_nhdsWithin] with r hr using add_lt_add_right (show t < r from hr) s
    · intro t
      refine ⟨Function.leftLim x (s+t), (hx.tendsto_nhdsLT_leftLim (s+t)).comp
        (tendsto_nhdsWithin_iff.mpr
          ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩)⟩
      filter_upwards [self_mem_nhdsWithin] with r hr using add_lt_add_right (show r < t from hr) s
  exact hc.sub IsCadlag.const

lemma increment_dj {x : Trace} {s t : ℝ≥0} (hx : IsCadlag x) (ht : 0 < t) :
    dj (increment x s) t = dj x (s+t) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hm : Tendsto (fun r : ℝ≥0 => s+r) (𝓝[<] t) (𝓝[<] (s+t)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.add continuous_id).continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using add_lt_add_right (show r < t from hr) s
  have hl : Function.leftLim (increment x s) t = Function.leftLim x (s+t) - x s :=
    tendsto_nhds_unique ((increment_cadlag hx s).tendsto_nhdsLT_leftLim t)
      (((hx.tendsto_nhdsLT_leftLim (s+t)).comp hm).sub (tendsto_const_nhds (x := x s)))
  rw [dj,hl,increment,dj]
  abel

/-- The UCP subsequence and the eventual fibre identity identify each jump.
The same bound works for every time in the given compact interval. -/
theorem dj_of_uniform {x : Trace} (hx : IsCadlag x) {t T : ℝ≥0}
    (ht : 0 < t) (hT : t ≤ T) {f : ℕ → Trace} {z : ℝ}
    (hu : ∀ᶠ k in atTop, ∀ v ≤ T, |f k v - x v| ≤ (1/2:ℝ)^k)
    (hj : ∀ᶠ k in atTop, Tendsto (fun r => f k t - f k r) (𝓝[<] t) (𝓝 z)) :
    dj x t = z := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hv : Tendsto (fun k : ℕ => 2 * (1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ)) (f := atTop (α := ℕ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hv
  filter_upwards [hu,hj] with k hk h
  have hd : Tendsto (fun r => x t - x r) (𝓝[<] t) (𝓝 (dj x t)) :=
    tendsto_const_nhds.sub (hx.tendsto_nhdsLT_leftLim t)
  apply le_of_tendsto (hd.sub h).abs
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrt := (show r < t from hr).le.trans hT
  change |x t - x r - (f k t - f k r)| ≤ 2 * (1/2:ℝ)^k
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp (hk _ hT)).1,
    (abs_le.mp (hk _ hT)).2,(abs_le.mp (hk _ hrt)).1,(abs_le.mp (hk _ hrt)).2])

open scoped ENNReal Classical
abbrev RawPoint := ℝ≥0 × ℝ × ℝ
def siteField (C : Set ℝ) (p : RawPoint) :=
  if 0 < p.1 ∧ p.2.1 ∈ C ∧ 0 < p.2.2 then p.2.2 else 0

lemma siteField_meas {C : Set ℝ} (hc : MeasurableSet C) : Measurable (siteField C) := by
  unfold siteField
  apply Measurable.ite
  · simp only [ofPred_and]
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_const measurable_fst
    · exact MeasurableSet.inter (measurable_snd.fst hc)
        (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd.snd)
  · exact measurable_snd.snd
  · exact measurable_const

structure SimpleInput (ν : Measure RawPoint) : Prop where
  support : ∀ᵐ p ∂ν, ν {p} ≠ 0
  unit : ∀ p : RawPoint, 0 < p.1 → ν {p} ≠ 0 → ν {p} = 1
  unique : ∀ p q : RawPoint, ν {p} ≠ 0 → ν {q} ≠ 0 → p.1 = q.1 → p = q

structure JumpLaw (ν : Measure RawPoint) (H : RawPoint → ℝ) (x : Trace) : Prop where
  atom : ∀ p : RawPoint, 0 < p.1 → ν {p} ≠ 0 → dj x p.1 = H p
  empty : ∀ t : ℝ≥0, 0 < t → (∀ p : RawPoint, p.1 = t → ν {p} = 0) → dj x t = 0

variable {ν : Measure RawPoint} {x : Trace} {H : RawPoint → ℝ}

lemma simple_nonzero (h : SimpleInput ν) (A : Set RawPoint) :
    ν A ≠ 0 ↔ ∃ p ∈ A, ν {p} ≠ 0 := by
  constructor
  · intro hA
    by_contra he
    apply hA
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h.support] with p hp hm using he ⟨p,hm,hp⟩
  · rintro ⟨p,hp,hq⟩ hA
    exact hq (measure_mono_null (singleton_subset_iff.mpr hp) hA)

def truncated (n : ℕ) (z : ℝ) := max (-(n:ℝ)) (min (n:ℝ) z)

lemma fibre_atom (h : SimpleInput ν) {p : RawPoint} (ht : 0 < p.1) (hp : ν {p} ≠ 0)
    (ρ : Measure RawPoint) [SigmaFinite ρ] (H : RawPoint → ℝ) :
    ∀ᶠ n in atTop, (∫ q in spanningSets ρ n ∩ {q : RawPoint | q.1 = p.1},
      truncated n (H q) ∂ν) = H p := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets ρ n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  obtain ⟨j,hj⟩ := exists_nat_ge |H p|
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop j] with n hn hn'
  have e : spanningSets ρ n ∩ {q : RawPoint | q.1 = p.1} =ᵐ[ν] ({p} : Set RawPoint) := by
    filter_upwards [h.support] with q hq
    constructor
    · intro hm
      exact h.unique q p hq hp hm.2
    · rintro (rfl : q = p)
      exact ⟨monotone_spanningSets ρ hn hk,rfl⟩
  have hbound := abs_le.mp (hj.trans (Nat.cast_le.mpr hn'))
  rw [setIntegral_congr_set e, integral_singleton,measureReal_def,h.unit p ht hp,
    ENNReal.toReal_one,one_smul,truncated,min_eq_right hbound.2,max_eq_right hbound.1]

lemma fibre_empty (h : SimpleInput ν) {t : ℝ≥0} (hz : ∀ p : RawPoint, p.1 = t → ν {p} = 0)
    (ρ : Measure RawPoint) [SigmaFinite ρ] (H : RawPoint → ℝ) (n : ℕ) :
    (∫ q in spanningSets ρ n ∩ {q : RawPoint | q.1 = t}, truncated n (H q) ∂ν) = 0 := by
  apply setIntegral_measure_zero
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h.support] with q hq hm using hq (hz q hm.2)

/-- A single increasing subsequence on each integer horizon controls all
times. The subsequence may depend on the horizon and the sample. -/
theorem jumpLaw_of_primitive (h : SimpleInput ν) (hx : IsCadlag x)
    (ρ : Measure RawPoint) [SigmaFinite ρ] (H : RawPoint → ℝ)
    (f : ℕ → Trace)
    (hj : ∀ n t, Tendsto (fun r => f n t - f n r) (𝓝[<] t)
      (𝓝 (∫ q in spanningSets ρ n ∩ {q : RawPoint | q.1 = t}, truncated n (H q) ∂ν)))
    (hu : ∀ m : ℕ, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᶠ k in atTop, ∀ v ≤ (m:ℝ≥0), |f (j k) v - x v| ≤ (1/2:ℝ)^k) :
    JumpLaw ν H x := by
  have at_time {t : ℝ≥0} (ht : 0 < t) {z : ℝ}
      (he : ∀ᶠ n in atTop, (∫ q in spanningSets ρ n ∩ {q : RawPoint | q.1 = t},
        truncated n (H q) ∂ν) = z) : dj x t = z := by
    obtain ⟨m,hm⟩ := exists_nat_ge t
    obtain ⟨j,hj',hj''⟩ := hu m
    apply dj_of_uniform hx ht hm (f := f ∘ j) hj''
    filter_upwards [hj'.tendsto_atTop.eventually he] with k hk
    rw [← hk]
    exact hj (j k) t
  exact ⟨fun _ ht hp => at_time ht (fibre_atom h ht hp ρ H),
    fun _ ht hz => at_time ht (Eventually.of_forall (fibre_empty h hz ρ H))⟩

def afterBox (s u : ℝ≥0) (C : Set ℝ) (V : Set TM) (M : ℝ) : Set RawPoint :=
  {p | ∃ t ∈ Ioc 0 u, p.1 = s+t ∧ p.2.1 ∈ C ∧ (t,p.2.2) ∈ V ∧ p.2.2 ≤ M}

/-- All real shifts, without a shift-dependent exceptional set. -/
theorem detect_after {C : Set ℝ} {V : Set TM} {M : ℝ}
    (h : SimpleInput ν) (hx : IsCadlag x) (hj : JumpLaw ν (siteField C) x)
    (ho : IsOpen V) (hv : ∀ q ∈ V, 0 < q.2) (s u : ℝ≥0) :
    detect u V M (increment x s) ↔ ν (afterBox s u C V M) ≠ 0 := by
  have hn (t) : (t,(0:ℝ)) ∉ V := fun hg => lt_irrefl (0:ℝ) (hv _ hg)
  rw [detect_iff (increment_cadlag hx s) ho hn,simple_nonzero h]
  constructor
  · rintro ⟨t,ht,hb,hm⟩
    rw [increment_dj hx ht.1] at hb hm
    have hp : 0 < s+t := lt_of_le_of_lt bot_le (lt_add_of_pos_right s ht.1)
    by_cases he : ∃ p : RawPoint, p.1 = s+t ∧ ν {p} ≠ 0
    · obtain ⟨p,hp',hn'⟩ := he
      rw [← hp',hj.atom p (hp' ▸ hp) hn',siteField] at hb hm
      split at hb
      · next hc =>
        rw [ite_eq_left hc] at hm
        exact ⟨p,⟨t,ht,hp',hc.2.1,hb,hm⟩,hn'⟩
      · exact (hn t hb).elim
    · have hz : ∀ p : RawPoint, p.1 = s+t → ν {p} = 0 :=
        fun p hp' => by_contra fun hp'' => he ⟨p,hp',hp''⟩
      rw [hj.empty _ hp hz] at hb
      exact (hn t hb).elim
  · rintro ⟨p,⟨t,ht,he,hc,hb,hm⟩,hp⟩
    have ht' : 0 < p.1 := he.symm ▸ lt_of_le_of_lt bot_le (lt_add_of_pos_right s ht.1)
    refine ⟨t,ht,?_⟩
    rw [increment_dj hx ht.1,← he,hj.atom p ht' hp,siteField,ite_eq_left ⟨ht',hc,hv _ hb⟩]
    exact ⟨hb,hm⟩

abbrev Cells (D : Finset ℤ) := ↥D → Trace
abbrev Test := countableBasis (ℝ × ℤ × ℝ)
variable {D : Finset ℤ}

def region (ε : ℝ) (i : ↥D) (B : Test) : Set TM :=
  {q | ε < q.2 ∧ ((q.1:ℝ),i.val,q.2) ∈ B.val}

lemma region_open (ε : ℝ) (i : ↥D) (B : Test) : IsOpen (region ε i B) :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_of_mem_countableBasis B.property).preimage
      (show Continuous (fun q : TM => ((q.1:ℝ),i.val,q.2)) by fun_prop))

def bits (u : ℝ≥0) (ε M : ℝ) (w : Cells D) (B : Test) : ℕ :=
  if ∃ i, detect u (region ε i B) M (w i) then 1 else 0

theorem bits_meas (D : Finset ℤ) (u : ℝ≥0) (ε M : ℝ) :
    Measurable (bits (D := D) u ε M) := by
  apply Measurable.of_eval
  intro B
  have hm : MeasurableSet {w : Cells D | ∃ i, detect u (region ε i B) M (w i)} := by
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    have hev : Measurable (fun w : Cells D => w i) := measurable_pi_apply i
    exact hev (detect_meas u (region ε i B) M)
  exact Measurable.ite hm measurable_const measurable_const

theorem bits_congr {w v : Cells D} {u : ℝ≥0} (h : ∀ i, EqOn (w i) (v i) (Iic u))
    (ε M : ℝ) : bits u ε M w = bits u ε M v := by
  funext B
  have he : (∃ i, detect u (region ε i B) M (w i)) ↔
      (∃ i, detect u (region ε i B) M (v i)) := exists_congr fun i => detect_congr (h i)
  simp only [bits,he]

def futureCells (w : Cells D) (s : ℝ≥0) : Cells D := fun i => increment (w i) s

theorem bits_of_measure {C : ↥D → Set ℝ} {w : Cells D}
    (h : SimpleInput ν) (hx : ∀ i, IsCadlag (w i))
    (hj : ∀ i, JumpLaw ν (siteField (C i)) (w i))
    {ε : ℝ} (hε : 0 < ε) (s u : ℝ≥0) (M : ℝ) (i : ↥D) (B : Test) :
    detect u (region ε i B) M (futureCells w s i) ↔
      ν (afterBox s u (C i) (region ε i B) M) ≠ 0 :=
  detect_after h (hx i) (hj i) (region_open ..) (fun _ hp => hε.trans hp.1) s u

def truncateCells (w : Cells D) (u : ℝ≥0) : Cells D := fun i r => w i (min u r)

lemma truncateCells_eq (w : Cells D) (u : ℝ≥0) (i : ↥D) :
    EqOn (truncateCells w u i) (w i) (Iic u) := by
  intro r hr
  exact congrArg (w i) (min_eq_right hr)

theorem read_prefix_meas {Ω E V : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace V] {u : ℝ≥0} {W : Ω → Cells D} {a : Ω → E}
    (hw : ∀ i r, r ≤ u → Measurable (fun ω => W ω i r)) (ha : Measurable a)
    (f : E × Cells D → V) (hf : Measurable f)
    (hc : ∀ b w v, (∀ i, EqOn (w i) (v i) (Iic u)) → f (b,w) = f (b,v)) :
    Measurable (fun ω => f (a ω,W ω)) := by
  have hm : Measurable (fun ω => truncateCells (W ω) u) :=
    Measurable.of_eval fun i => Measurable.of_eval fun r => hw i _ (min_le_left u r)
  have he : (fun ω => f (a ω,W ω)) = f ∘ fun ω => (a ω,truncateCells (W ω) u) :=
    funext fun ω => (hc _ _ _ (truncateCells_eq (W ω) u)).symm
  rw [he]
  exact hf.comp (ha.prodMk hm)

def query (C : Set ℝ) (u : ℝ≥0) (ε M : ℝ) (i : ↥D) (B : Test) : Set RawPoint :=
  (Ioc 0 u ×ˢ C ×ˢ Ioc ε M) ∩ {q | ((q.1:ℝ),i.val,q.2.2) ∈ B.val}

def pushTime (s : ℝ≥0) (A : Set RawPoint) :=
  (fun p : RawPoint => (s+p.1,p.2)) '' (A ∩ {p | 0 < p.1})

theorem pushTime_query (C : Set ℝ) (s u : ℝ≥0) (ε M : ℝ) (i : ↥D) (B : Test) :
    pushTime s (query C u ε M i B) = afterBox s u C (region ε i B) M := by
  ext p
  constructor
  · rintro ⟨⟨t,y,z⟩,⟨⟨⟨ht,hy,hz⟩,hb⟩,_⟩,rfl⟩
    exact ⟨t,ht,rfl,hy,⟨hz.1,hb⟩,hz.2⟩
  · rintro ⟨t,ht,he,hc,⟨hε,hb⟩,hm⟩
    exact ⟨(t,p.2),⟨⟨⟨ht,hc,hε,hm⟩,hb⟩,ht.1⟩,Prod.ext he.symm rfl⟩

def rawBits (C : ↥D → Set ℝ) (ν : Measure RawPoint) (s u : ℝ≥0) (ε M : ℝ) (B : Test) : ℕ :=
  if ∃ i, ν (pushTime s (query (C i) u ε M i B)) ≠ 0 then 1 else 0

theorem rawBits_eq {C : ↥D → Set ℝ} {w : Cells D}
    (h : SimpleInput ν) (hx : ∀ i, IsCadlag (w i))
    (hj : ∀ i, JumpLaw ν (siteField (C i)) (w i))
    {ε : ℝ} (hε : 0 < ε) (s u : ℝ≥0) (M : ℝ) :
    rawBits C ν s u ε M = bits u ε M (futureCells w s) := by
  funext B
  have he (i : ↥D) := bits_of_measure h hx hj hε s u M i B
  simp only [rawBits,bits,pushTime_query,he]

abbrev Vec (D : Finset ℤ) := ↥D → ℝ
abbrev Trial (D : Finset ℤ) := Vec D × (ℕ → Test → ℕ) → Vec D

/-- All levels use the *same* horizon, initial state and input for a given
query. The selected schemes depend only on the model and deterministic time. -/
def assemble (E : ℝ≥0 → ℕ → Trial D) (eps : ℝ≥0 → ℕ → ℕ → ℝ) (cap : ℕ → ℝ)
    (p : Vec D × Cells D) (u : ℝ≥0) :=
  limUnder atTop (fun n => E u n (p.1,fun j => bits u (eps u n j) (cap n) p.2))

theorem assemble_meas {E : ℝ≥0 → ℕ → Trial D} (he : ∀ u n, Measurable (E u n))
    (eps : ℝ≥0 → ℕ → ℕ → ℝ) (cap : ℕ → ℝ) : Measurable (assemble E eps cap) := by
  apply Measurable.of_eval
  intro u
  have hm (n : ℕ) : Measurable (fun p : Vec D × Cells D =>
      E u n (p.1,fun j => bits u (eps u n j) (cap n) p.2)) :=
    (he u n).comp (measurable_fst.prodMk
      (Measurable.of_eval fun j => (bits_meas D _ _ _).comp measurable_snd))
  exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (hm n).stronglyMeasurable)).measurable

theorem assemble_prefix {E : ℝ≥0 → ℕ → Trial D} {eps : ℝ≥0 → ℕ → ℕ → ℝ} {cap : ℕ → ℝ}
    {w v : Cells D} {u : ℝ≥0} (a : Vec D) (h : ∀ i, EqOn (w i) (v i) (Iic u)) :
    EqOn (assemble E eps cap (a,w)) (assemble E eps cap (a,v)) (Iic u) := by
  intro r hr
  have h' (i) : EqOn (w i) (v i) (Iic r) := (h i).mono (Iic_subset_Iic.mpr hr)
  simp only [assemble,bits_congr h']

theorem assembled_at_cut {Ω : Type*} [m : MeasurableSpace Ω] {E : ℝ≥0 → ℕ → Trial D}
    (he : ∀ u n, Measurable (E u n)) (eps : ℝ≥0 → ℕ → ℕ → ℝ) (cap : ℕ → ℝ)
    {W : Ω → Cells D} {a : Ω → Vec D} {u : ℝ≥0}
    (hw : ∀ i r, r ≤ u → Measurable (fun ω => W ω i r)) (ha : Measurable a) :
    Measurable (fun ω => assemble E eps cap (a ω,W ω) u) :=
  read_prefix_meas hw ha _ ((measurable_pi_apply u).comp (assemble_meas he eps cap))
    (fun b _ _ h => assemble_prefix b h (mem_Iic.mpr le_rfl))

theorem assemble_eq {C : ↥D → Set ℝ} {w : Cells D}
    (h : SimpleInput ν) (hx : ∀ i, IsCadlag (w i))
    (hj : ∀ i, JumpLaw ν (siteField (C i)) (w i))
    (E : ℝ≥0 → ℕ → Trial D) {eps : ℝ≥0 → ℕ → ℕ → ℝ} (he : ∀ u n j, 0 < eps u n j)
    (cap : ℕ → ℝ) (a : Vec D) (s u : ℝ≥0) :
    assemble E eps cap (a,futureCells w s) u =
      limUnder atTop (fun n => E u n (a,fun j => rawBits C ν s u (eps u n j) (cap n))) := by
  simp only [assemble,rawBits_eq h hx hj (he _ _ _)]

end SHEUnified.G20Cells
end
#check SHEUnified.G20Cells.detect_iff
#print axioms SHEUnified.G20Cells.detect_iff
#check SHEUnified.G20Cells.increment_dj
#print axioms SHEUnified.G20Cells.increment_dj
#check SHEUnified.G20Cells.dj_of_uniform
#print axioms SHEUnified.G20Cells.dj_of_uniform
#check SHEUnified.G20Cells.jumpLaw_of_primitive
#print axioms SHEUnified.G20Cells.jumpLaw_of_primitive
#check SHEUnified.G20Cells.detect_after
#print axioms SHEUnified.G20Cells.detect_after
#check SHEUnified.G20Cells.rawBits_eq
#print axioms SHEUnified.G20Cells.rawBits_eq
#check SHEUnified.G20Cells.assemble_eq
#print axioms SHEUnified.G20Cells.assemble_eq
#check SHEUnified.G20Cells.assemble_meas
#print axioms SHEUnified.G20Cells.assemble_meas
#check SHEUnified.G20Cells.assemble_prefix
#print axioms SHEUnified.G20Cells.assemble_prefix
#check SHEUnified.G20Cells.assembled_at_cut
#print axioms SHEUnified.G20Cells.assembled_at_cut
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
namespace SHEUnified.G20Cells

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : ℝ≥0 → MeasurableSpace Ω} {τ : Ω → WithTop ℝ≥0} {A : Set Ω} {D : Finset ℤ}

def atGrid (n k : ℕ) : ℝ≥0 := (k:ℝ≥0) / (n+1)
def bin (τ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) :=
  ⌈(τ ω).untopD 0 * (n+1)⌉₊
def cutApprox (τ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) :=
  atGrid n (bin τ n ω)
def sliceAt (τ : Ω → WithTop ℝ≥0) (A : Set Ω) (n k : ℕ) :=
  (A ∩ {ω | τ ω ≠ ⊤}) ∩ {ω | bin τ n ω = k}

omit m in
lemma bin_le {ω : Ω} (hf : τ ω ≠ ⊤) (n k : ℕ) :
    bin τ n ω ≤ k ↔ τ ω ≤ ↑(atGrid n k) := by
  unfold bin atGrid
  cases h : τ ω with
  | top => exact (hf h).elim
  | coe t =>
    rw [WithTop.coe_le_coe,Nat.ceil_le,le_div_iff₀ (by positivity)]
    rfl

omit m in
lemma sliceAt_meas (hm : Monotone F)
    (ha : ∀ t, MeasurableSet[F t] (A ∩ {ω | τ ω ≤ ↑t})) (n k : ℕ) :
    MeasurableSet[F (atGrid n k)] (sliceAt τ A n k) := by
  let J := fun j => A ∩ {ω | τ ω ≤ ↑(atGrid n j)}
  have eq : sliceAt τ A n k = J k \ ⋃ j : ℕ, ⋃ (_ : j < k), J j := by
    ext ω
    constructor
    · rintro ⟨⟨ha,hf⟩,he⟩
      refine ⟨⟨ha,(bin_le hf n k).mp (le_of_eq he)⟩,?_⟩
      intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      obtain ⟨hlt,hm⟩ := mem_iUnion.mp hj
      exact hlt.not_ge (he ▸ (bin_le hf n j).mpr hm.2)
    · rintro ⟨⟨ha,hk⟩,hj⟩
      have hf : τ ω ≠ ⊤ := by
        intro h
        exact (WithTop.coe_lt_top (atGrid n k)).not_ge (h ▸ (show τ ω ≤ ↑(atGrid n k) from hk))
      refine ⟨⟨ha,hf⟩,le_antisymm ((bin_le hf n k).mpr hk) (le_of_not_gt ?_)⟩
      intro hlt
      exact hj (mem_iUnion.mpr ⟨bin τ n ω,mem_iUnion.mpr
        ⟨hlt,ha,(bin_le hf n _).mp le_rfl⟩⟩)
  rw [eq]
  refine (ha _).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => ?_)
  apply hm (show atGrid n j ≤ atGrid n k from
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj.le) (by positivity))
  exact ha _

omit m in
lemma sliceAt_union (τ : Ω → WithTop ℝ≥0) (A : Set Ω) (n : ℕ) :
    (⋃ k, sliceAt τ A n k) = A ∩ {ω | τ ω ≠ ⊤} := by
  ext ω
  exact ⟨fun h => (mem_iUnion.mp h).elim fun _ hk => hk.1,
    fun h => mem_iUnion.mpr ⟨_,h,rfl⟩⟩

lemma bin_meas (hm : Monotone F) (hle : ∀ t, F t ≤ m)
    (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t}) (n k : ℕ) :
    MeasurableSet {ω | bin τ n ω = k} := by
  have hs (j) : MeasurableSet (sliceAt τ univ n j) := hle _ _
    (sliceAt_meas hm (fun t => MeasurableSet.univ.inter (ht t)) n j)
  have eq : {ω | bin τ n ω = k} =
      sliceAt τ univ n k ∪ ((⋃ j, sliceAt τ univ n j)ᶜ ∩ { _ω : Ω | (0 : ℕ) = k}) := by
    rw [sliceAt_union]
    ext ω
    by_cases he : τ ω = ⊤
    · simp [sliceAt,bin,he]
    · simp [sliceAt,he]
  rw [eq]
  exact (hs _).union ((MeasurableSet.iUnion hs).compl.inter (MeasurableSet.const _))

lemma grid_meas {E : Type*} [MeasurableSpace E] {f : ℝ≥0 → Ω → E}
    (hm : Monotone F) (hle : ∀ t, F t ≤ m)
    (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t}) (hf : ∀ t, Measurable (f t)) (n : ℕ) :
    Measurable (fun ω => f (cutApprox τ n ω) ω) := by
  intro B hB
  have eq : (fun ω => f (cutApprox τ n ω) ω) ⁻¹' B =
      ⋃ k, {ω | bin τ n ω = k} ∩ f (atGrid n k) ⁻¹' B := by
    ext ω
    constructor
    · exact fun h => mem_iUnion.mpr ⟨_,rfl,h⟩
    · intro h
      obtain ⟨k,hk,hf⟩ := mem_iUnion.mp h
      change f (atGrid n (bin τ n ω)) ω ∈ B
      rw [show bin τ n ω = k from hk]
      exact hf
  rw [eq]
  exact MeasurableSet.iUnion fun k => (bin_meas hm hle ht n k).inter (hf _ hB)

lemma grid_factor {E : Type*} [MeasurableSpace E] {f : ℝ≥0 → Ω → E}
    (hm : Monotone F) (hle : ∀ t, F t ≤ m) (hf : ∀ t, Measurable (f t))
    (ha : ∀ t, MeasurableSet[F t] (A ∩ {ω | τ ω ≤ ↑t})) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (B : Set E) (hb : MeasurableSet B) {p : ℝ≥0∞}
    (fixed : ∀ t H, MeasurableSet[F t] H → P (H ∩ (f t) ⁻¹' B) = P H * p) (n : ℕ) :
    P (A ∩ (fun ω => f (cutApprox τ n ω) ω) ⁻¹' B) = P A * p := by
  let H := sliceAt τ A n
  have hd : Pairwise (fun i j => Disjoint (H i) (H j)) := by
    intro i j hij
    exact disjoint_left.mpr fun ω hi hj =>
      hij ((show bin τ n ω = i from hi.2).symm.trans hj.2)
  have hm' (k) : MeasurableSet (H k) := hle _ _ (sliceAt_meas hm ha n k)
  have ea : A =ᵐ[P] ⋃ k, H k := by
    rw [show (⋃ k, H k) = _ from sliceAt_union τ A n]
    filter_upwards [hfin] with ω hw
    simp [hw]
  have eb : A ∩ (fun ω => f (cutApprox τ n ω) ω) ⁻¹' B =ᵐ[P]
      ⋃ k, H k ∩ (f (atGrid n k)) ⁻¹' B := by
    filter_upwards [hfin] with ω hw
    constructor
    · rintro ⟨h,h'⟩
      exact mem_iUnion.mpr ⟨bin τ n ω,⟨⟨h,hw⟩,rfl⟩,h'⟩
    · intro h
      obtain ⟨k,hk,hb'⟩ := mem_iUnion.mp h
      have he : bin τ n ω = k := hk.2
      refine ⟨hk.1.1,?_⟩
      change f (atGrid n (bin τ n ω)) ω ∈ B
      rw [he]
      exact hb'
  rw [measure_congr eb,measure_congr ea,measure_iUnion hd hm',
    measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
      (fun k => (hm' k).inter (hf _ hb)), ← ENNReal.tsum_mul_right]
  exact tsum_congr fun k => fixed _ _ (sliceAt_meas hm ha n k)

abbrev Flat (D : Finset ℤ) := (↥D × ℝ≥0) → ℝ
def flatten (w : Cells D) : Flat D := fun z => w z.1 z.2
def expand (w : Flat D) : Cells D := fun i u => w (i,u)
lemma expand_meas (D : Finset ℤ) : Measurable (expand (D := D)) :=
  Measurable.of_eval fun i => Measurable.of_eval fun u => measurable_pi_apply (i,u)
lemma flatten_meas (D : Finset ℤ) : Measurable (flatten (D := D)) :=
  Measurable.of_eval fun z => (measurable_pi_apply z.2).comp (measurable_pi_apply z.1)

omit m in
lemma cutApprox_tendsto (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Tendsto (fun n => cutApprox τ n ω) atTop (𝓝[≥] ((τ ω).untopD 0)) := by
  let t := (τ ω).untopD 0
  have lo (n : ℕ) : t ≤ cutApprox τ n ω :=
    (le_div_iff₀ (by positivity : (0:ℝ≥0) < n+1)).mpr (Nat.le_ceil _)
  have hi (n : ℕ) : cutApprox τ n ω ≤ t + 1 / (n+1) := by
    have hp : (0:ℝ≥0) < n+1 := by positivity
    change (⌈t * (n+1)⌉₊:ℝ≥0) / (n+1) ≤ _
    conv => rhs; lhs; rw [← mul_div_cancel_right₀ t hp.ne']
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hp.le
  have ht : Tendsto (fun n : ℕ => t + 1 / (n+1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht lo hi,
      Eventually.of_forall lo⟩

omit m in
theorem future_tendsto (τ : Ω → WithTop ℝ≥0) (ω : Ω) (x : Trace)
    (hx : IsRightContinuous x) (r : ℝ≥0) :
    Tendsto (fun n => increment x (cutApprox τ n ω) r) atTop
      (𝓝 (increment x ((τ ω).untopD 0) r)) := by
  let t := (τ ω).untopD 0
  have l := cutApprox_tendsto τ ω
  obtain ⟨h,k⟩ := tendsto_nhdsWithin_iff.mp l
  have hp := isRightContinuous_iff_continuousWithinAt_Ici.mp hx
  have ht : Tendsto (fun n => cutApprox τ n ω + r) atTop (𝓝[≥] (t+r)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h.add tendsto_const_nhds,k.mono fun _ hk => add_le_add_left hk r⟩
  exact ((hp (t+r)).tendsto.comp ht).sub ((hp t).tendsto.comp l)

def independentFuture (P : Measure Ω) (F : ℝ≥0 → MeasurableSpace Ω) (Z : Ω → Cells D) : Prop :=
  ∀ t H, MeasurableSet[F t] H → ∀ B : Set (Cells D), MeasurableSet B →
    P (H ∩ (fun ω => futureCells (Z ω) t) ⁻¹' B) =
      P H * P ((fun ω => futureCells (Z ω) 0) ⁻¹' B)

/-- Any right-continuous process with stationary independent future
increments relative to F. No PRM, completeness, or right continuity of F.
The possible infinite value of the cut only changes a null set. -/
theorem stopped_cell_law [IsFiniteMeasure P] {Z : Ω → Cells D}
    (hm : Monotone F) (hle : ∀ t, F t ≤ m)
    (hZ : ∀ i r, Measurable (fun ω => Z ω i r))
    (hc : ∀ ω i, IsRightContinuous (Z ω i)) (law : independentFuture P F Z)
    (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t}) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (ha : ∀ t, MeasurableSet[F t] (A ∩ {ω | τ ω ≤ ↑t})) (ha' : MeasurableSet A)
    (B : Set (Cells D)) (hb : MeasurableSet B) :
    P (A ∩ (fun ω => futureCells (Z ω) ((τ ω).untopD 0)) ⁻¹' B) =
      P A * P ((fun ω => futureCells (Z ω) 0) ⁻¹' B) := by
  let g : ℝ≥0 → Ω → Flat D := fun r ω => flatten (futureCells (Z ω) r)
  let X : ℕ → (↥D × ℝ≥0) → Ω → ℝ := fun n z ω => g (cutApprox τ n ω) ω z
  let Y : (↥D × ℝ≥0) → Ω → ℝ := fun z ω => g ((τ ω).untopD 0) ω z
  have hg (r : ℝ≥0) : Measurable (g r) :=
    Measurable.of_eval fun z => (hZ z.1 (r+z.2)).sub (hZ z.1 r)
  have hx (n z) : Measurable (X n z) :=
    (measurable_pi_apply z).comp (grid_meas hm hle ht hg n)
  have hy (z ω) : Tendsto (fun n => X n z ω) atTop (𝓝 (Y z ω)) :=
    future_tendsto τ ω _ (hc ω z.1) z.2
  have my (z) : Measurable (Y z) :=
    measurable_of_tendsto_metrizable (fun n => hx n z) (tendsto_pi_nhds.mpr (hy z))
  have hv (z) : TendstoInMeasure P (fun n => X n z) atTop (Y z) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hx n z).aestronglyMeasurable) (ae_of_all _ (hy z))
  have approx (n) (S : Set (Flat D)) (hs : MeasurableSet S) :
      P (A ∩ (fun ω z => X n z ω) ⁻¹' S) = P A * P ((g 0) ⁻¹' S) :=
    grid_factor hm hle hg ha hf S hs
      (fun t H hH => law t H hH _ (flatten_meas D hs)) n
  exact Unified.Shift.profile_law (X := X) (Y := Y) (Z := fun z ω => g 0 ω z)
    hx my (fun z => (measurable_pi_apply z).comp (hg 0)) hv ha' approx _ (expand_meas D hb)

def atCut (Z : Ω → Cells D) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :=
  futureCells (Z ω) ((τ ω).untopD 0)
def originalIncrements (Z : Ω → Cells D) (ω : Ω) := futureCells (Z ω) 0

theorem atCut_meas {Z : Ω → Cells D}
    (hm : Monotone F) (hle : ∀ t, F t ≤ m)
    (hZ : ∀ i r, Measurable (fun ω => Z ω i r))
    (hc : ∀ ω i, IsRightContinuous (Z ω i))
    (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t}) : Measurable (atCut Z τ) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro r
  let f := fun t ω => increment (Z ω i) t r
  have hg (t) : Measurable (f t) := (hZ i (t+r)).sub (hZ i t)
  exact measurable_of_tendsto_metrizable (grid_meas hm hle ht hg)
    (tendsto_pi_nhds.mpr fun ω => future_tendsto τ ω _ (hc ω i) r)

/-- Joint law of any initial observation at the cut and the *entire* shifted
cell input in the coordinate sigma algebra. No condition on its moments. -/
theorem joint_law [IsFiniteMeasure P] {E : Type*} [MeasurableSpace E] {a : Ω → E}
    {Z : Ω → Cells D}
    (hm : Monotone F) (hle : ∀ t, F t ≤ m)
    (hZ : ∀ i r, Measurable (fun ω => Z ω i r))
    (hc : ∀ ω i, IsRightContinuous (Z ω i)) (law : independentFuture P F Z)
    (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t}) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (ha : Measurable a)
    (ha' : ∀ A, MeasurableSet A → ∀ t, MeasurableSet[F t] (a ⁻¹' A ∩ {ω | τ ω ≤ ↑t})) :
    P.map (fun ω => (a ω,atCut Z τ ω)) =
      (P.map a).prod (P.map (originalIncrements Z)) := by
  have hz0 : Measurable (originalIncrements Z) :=
    Measurable.of_eval fun i => Measurable.of_eval fun r => (hZ i (0+r)).sub (hZ i 0)
  have hst := atCut_meas hm hle hZ hc ht
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply (ha.prodMk hst) (hA.prod hB),Measure.map_apply ha hA,Measure.map_apply hz0 hB]
  exact stopped_cell_law hm hle hZ hc law ht hf (ha' A hA) (ha hA) B hB

/-- Transfer any measurable test of the initial data and future increments
from a reference driver with the same increment law. -/
theorem transfer [IsFiniteMeasure P] {E : Type*} [MeasurableSpace E] {a : Ω → E}
    {Z : Ω → Cells D} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsFiniteMeasure Q]
    {W : Ξ → Cells D} (hW : Measurable W)
    (eqLaw : P.map (originalIncrements Z) = Q.map W)
    (hm : Monotone F) (hle : ∀ t, F t ≤ m)
    (hZ : ∀ i r, Measurable (fun ω => Z ω i r))
    (hc : ∀ ω i, IsRightContinuous (Z ω i)) (law : independentFuture P F Z)
    (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t}) (hf : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (ha : Measurable a)
    (ha' : ∀ A, MeasurableSet A → ∀ t, MeasurableSet[F t] (a ⁻¹' A ∩ {ω | τ ω ≤ ↑t}))
    {R : E → Cells D → Prop} (hR : MeasurableSet {p : E × Cells D | R p.1 p.2})
    (hr : ∀ᵐ b ∂P.map a, ∀ᵐ ξ ∂Q, R b (W ξ)) :
    ∀ᵐ ω ∂P, R (a ω) (atCut Z τ ω) := by
  have hst := atCut_meas hm hle hZ hc ht
  have h : ∀ᵐ p ∂P.map (fun ω => (a ω,atCut Z τ ω)), R p.1 p.2 := by
    rw [joint_law hm hle hZ hc law ht hf ha ha',eqLaw,ae_iff]
    apply (Measure.measure_prod_null hR.compl).mpr
    filter_upwards [hr] with b hb
    have hmb : Measurable (Prod.mk b : Cells D → E × Cells D) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hW (hmb hR.compl)]
    exact ae_iff.mp hb
  exact ae_of_ae_map (ha.prodMk hst).aemeasurable h

end SHEUnified.G20Cells
end
#check SHEUnified.G20Cells.grid_factor
#print axioms SHEUnified.G20Cells.grid_factor
#check SHEUnified.G20Cells.future_tendsto
#print axioms SHEUnified.G20Cells.future_tendsto
#check SHEUnified.G20Cells.stopped_cell_law
#print axioms SHEUnified.G20Cells.stopped_cell_law
#check SHEUnified.G20Cells.atCut_meas
#print axioms SHEUnified.G20Cells.atCut_meas
#check SHEUnified.G20Cells.joint_law
#print axioms SHEUnified.G20Cells.joint_law
#check SHEUnified.G20Cells.transfer
#print axioms SHEUnified.G20Cells.transfer
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
namespace SHEUnified.G20Cells
variable {Ω : Type*} {F : ℝ≥0 → MeasurableSpace Ω}
    {τ : Ω → WithTop ℝ≥0} {D : Finset ℤ} {Z : Ω → Cells D}

def boundedStop (τ : Ω → WithTop ℝ≥0) (v : ℝ≥0) (ω : Ω) := min (τ ω) (↑v)

lemma boundedStop_meas (hm : Monotone F) (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t})
    (v t : ℝ≥0) : MeasurableSet[F v] {ω | boundedStop τ v ω ≤ ↑t} := by
  by_cases hv : v ≤ t
  · simp only [boundedStop,min_le_iff,WithTop.coe_le_coe,hv,or_true,ofPred_true]
    exact MeasurableSet.univ
  · simp only [boundedStop,min_le_iff,WithTop.coe_le_coe,hv,or_false]
    exact hm (le_of_not_ge hv) _ (ht t)

def clipped (Z : Ω → Cells D) (τ : Ω → WithTop ℝ≥0) (v : ℝ≥0) (ω : Ω)
    (i : ↥D) (r : ℝ≥0) := Z ω i (min v (((boundedStop τ v ω).untopD 0)+r))

theorem clipped_meas
    (hm : Monotone F) (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t})
    (hz : ∀ i r, Measurable[F r] (fun ω => Z ω i r))
    (hc : ∀ ω i, IsRightContinuous (Z ω i)) (v : ℝ≥0) (i : ↥D) (r : ℝ≥0) :
    Measurable[F v] (fun ω => clipped Z τ v ω i r) := by
  let : MeasurableSpace Ω := F v
  let g := fun t ω => Z ω i (min v (t+r))
  have hg (t) : Measurable[F v] (g t) := (hz i _).mono (hm (min_le_left v _)) le_rfl
  have h := grid_meas (m := F v) (F := fun _ => F v) (monotone_const)
    (fun _ => le_rfl) (boundedStop_meas hm ht v) hg
  apply measurable_of_tendsto_metrizable h
  apply tendsto_pi_nhds.mpr
  intro ω
  obtain ⟨h1,h2⟩ := tendsto_nhdsWithin_iff.mp (cutApprox_tendsto (boundedStop τ v) ω)
  refine (isRightContinuous_iff_continuousWithinAt_Ici.mp (hc ω i)
    (min v ((boundedStop τ v ω).untopD 0+r))).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.min (h1.add tendsto_const_nhds),?_⟩)
  exact h2.mono fun _ hω => min_le_min le_rfl (add_le_add_left hω r)

def observed (Z : Ω → Cells D) (τ : Ω → WithTop ℝ≥0) (v : ℝ≥0) (ω : Ω) : Cells D :=
  fun i r => clipped Z τ v ω i r - clipped Z τ v ω i 0

lemma observed_prefix {v u : ℝ≥0} {ω : Ω} (h : τ ω + ↑u ≤ ↑v) (i : ↥D) :
    EqOn (observed Z τ v ω i) (atCut Z τ ω i) (Iic u) := by
  have htv : τ ω ≤ ↑v := le_trans le_self_add h
  intro r hr
  have eq : boundedStop τ v ω = τ ω := min_eq_left htv
  simp only [observed,clipped,eq,atCut,futureCells,increment,add_zero]
  cases he : τ ω with
  | top => exact ((WithTop.coe_lt_top v).not_ge (he ▸ htv)).elim
  | coe s =>
    rw [he,← WithTop.coe_add,WithTop.coe_le_coe] at h
    change Z ω i (min v (s+r)) - Z ω i (min v s) = Z ω i (s+r) - Z ω i s
    rw [min_eq_right ((add_le_add_right (show r ≤ u from hr) s).trans h),
      min_eq_right (le_trans le_self_add h)]

lemma translated_stop (hm : Monotone F)
    (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t}) (u v : ℝ≥0) :
    MeasurableSet[F v] {ω | τ ω + ↑u ≤ ↑v} := by
  by_cases h : u ≤ v
  · have he : {ω | τ ω + ↑u ≤ ↑v} = {ω | τ ω ≤ ↑(v-u)} := by
      ext ω
      cases he : τ ω with
      | top =>
        simp only [mem_ofPred_eq,he]
        rw [WithTop.top_add]
        exact iff_of_false (WithTop.coe_lt_top v).not_ge (WithTop.coe_lt_top (v-u)).not_ge
      | coe t =>
        simp only [mem_ofPred_eq,he,← WithTop.coe_add,WithTop.coe_le_coe]
        exact (le_tsub_iff_right h).symm
    rw [he]
    exact hm tsub_le_self _ (ht _)
  · have he : {ω | τ ω + ↑u ≤ ↑v} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hw
      exact h (WithTop.coe_le_coe.mp (le_trans le_add_self hw))
    rw [he]
    exact @MeasurableSet.empty Ω (F v)

variable {E V : Type*} [MeasurableSpace E] [MeasurableSpace V] {a : Ω → E}

def pastValue [Zero E] (a : Ω → E) (τ : Ω → WithTop ℝ≥0) (v : ℝ≥0) :=
  {ω | τ ω ≤ ↑v}.indicator a

lemma pastValue_meas [Zero E]
    (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t})
    (ha : ∀ A, MeasurableSet A → ∀ t, MeasurableSet[F t] (a ⁻¹' A ∩ {ω | τ ω ≤ ↑t}))
    (v : ℝ≥0) : Measurable[F v] (pastValue a τ v) := by
  let : MeasurableSpace Ω := F v
  intro B hB
  let H := {ω | τ ω ≤ ↑v}
  have he : pastValue a τ v ⁻¹' B = (a ⁻¹' B ∩ H) ∪ (Hᶜ ∩ {_ω : Ω | (0:E) ∈ B}) := by
    ext ω
    change H.indicator a ω ∈ B ↔ (a ω ∈ B ∧ ω ∈ H) ∨ (ω ∉ H ∧ (0:E) ∈ B)
    by_cases h : ω ∈ H
    · rw [indicator_of_mem h]
      simp only [h,not_true_eq_false,false_and,or_false,and_true]
    · rw [indicator_of_notMem h]
      simp only [h,not_false_eq_true,and_false,true_and,false_or]
  rw [he]
  exact (ha _ hB v).union ((ht v).compl.inter (MeasurableSet.const _))

/-- The two requirements on inverse images in the stopped sigma algebra
of τ+u. No right continuity or completion hypothesis on the filtration. -/
theorem stopped_readout [Zero E]
    (hm : Monotone F) (ht : ∀ t, MeasurableSet[F t] {ω | τ ω ≤ ↑t})
    (hz : ∀ i r, Measurable[F r] (fun ω => Z ω i r))
    (hc : ∀ ω i, IsRightContinuous (Z ω i))
    (ha : Measurable[⨆ t, F t] a)
    (ha' : ∀ A, MeasurableSet A → ∀ t, MeasurableSet[F t] (a ⁻¹' A ∩ {ω | τ ω ≤ ↑t}))
    (u : ℝ≥0) (f : E × Cells D → V) (hf : Measurable f)
    (hp : ∀ b w v, (∀ i, EqOn (w i) (v i) (Iic u)) → f (b,w) = f (b,v))
    (B : Set V) (hb : MeasurableSet B) :
    MeasurableSet[⨆ t, F t] ((fun ω => f (a ω,atCut Z τ ω)) ⁻¹' B) ∧
    ∀ v : ℝ≥0, MeasurableSet[F v] (((fun ω => f (a ω,atCut Z τ ω)) ⁻¹' B) ∩
      {ω | τ ω + ↑u ≤ ↑v}) := by
  constructor
  · let : MeasurableSpace Ω := ⨆ t, F t
    have hz' (i r) := (hz i r).mono (le_iSup F r) le_rfl
    have hcut := atCut_meas (m := ⨆ t, F t) hm (le_iSup F) hz' hc ht
    exact hf.comp (ha.prodMk hcut) hb
  · intro v
    let : MeasurableSpace Ω := F v
    let a' := pastValue a τ v
    let w' := observed Z τ v
    have ma : Measurable a' := pastValue_meas ht ha' v
    have mw : Measurable w' := Measurable.of_eval fun i => Measurable.of_eval fun r =>
      (clipped_meas hm ht hz hc v i r).sub (clipped_meas hm ht hz hc v i 0)
    let H := {ω | τ ω + ↑u ≤ ↑v}
    have eq : ((fun ω => f (a ω,atCut Z τ ω)) ⁻¹' B) ∩ H =
        ((fun ω => f (a' ω,w' ω)) ⁻¹' B) ∩ H := by
      ext ω
      by_cases h : ω ∈ H
      · have he : a' ω = a ω := indicator_of_mem (show τ ω ≤ ↑v from le_trans le_self_add h) a
        have ht' : f (a' ω,w' ω) = f (a ω,atCut Z τ ω) := by
          rw [he]
          exact hp _ _ _ (observed_prefix h)
        simp only [mem_inter_iff,mem_preimage,ht']
      · simp [h]
    rw [eq]
    exact (hf.comp (ma.prodMk mw) hb).inter (translated_stop hm ht u v)

end SHEUnified.G20Cells
end
#check SHEUnified.G20Cells.clipped_meas
#print axioms SHEUnified.G20Cells.clipped_meas
#check SHEUnified.G20Cells.observed_prefix
#print axioms SHEUnified.G20Cells.observed_prefix
#check SHEUnified.G20Cells.translated_stop
#print axioms SHEUnified.G20Cells.translated_stop
#check SHEUnified.G20Cells.pastValue_meas
#print axioms SHEUnified.G20Cells.pastValue_meas
#check SHEUnified.G20Cells.stopped_readout
#print axioms SHEUnified.G20Cells.stopped_readout
