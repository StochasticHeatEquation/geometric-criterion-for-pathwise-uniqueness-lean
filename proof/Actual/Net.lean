import Actual.Approximation
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
variable {E : Type*} [TopologicalSpace E] {read : E → ℝ≥0 → ℝ → ℝ≥0}
    {a γ : ℝ} {g : Test} {T : ℝ≥0}

variable {b : Scheme a}

structure Admissible (a γ : ℝ) : Prop where
  lower : 1 < a
  upper : a ≤ 2
  power : 1/a ≤ γ
  sub : γ < 1

theorem Admissible.pos (h : Admissible a γ) : 0 < γ :=
  (one_div_pos.mpr (zero_lt_one.trans h.lower)).trans_le h.power

theorem Admissible.low (h : Admissible a γ) : 1 ≤ γ*a :=
  (div_le_iff₀ (zero_lt_one.trans h.lower)).mp h.power

theorem Admissible.high (h : Admissible a γ) : γ*a ≤ 2 :=
  (mul_le_of_le_one_left (zero_lt_one.trans h.lower).le h.sub.le).trans h.upper

theorem target_cont (b : Scheme a) (h : Admissible a γ) (hg : Good g) (hr : Coords read)
    (x : E) (T : ℝ≥0) :
    Tendsto (fun y => gap a T (target b γ g read y) (target b γ g read x)) (𝓝 x) (𝓝 0) := by
  have hj := joint_motion b h.pos h.sub.le h.lower.le h.low h.high hg hr x T
    (tendsto_snd (f:=(atTop : Filter ℕ))) tendsto_fst
  refine tendsto_order.mpr ⟨fun _ ha => (not_lt_of_ge zero_le ha).elim,?_⟩
  intro d hd
  have hh := ENNReal.half_pos hd.ne'
  obtain ⟨p,hp,q,hq,hw⟩ := eventually_prod_iff.mp (hj.eventually (gt_mem_nhds hh))
  filter_upwards [hq] with y hy
  have hl := at_fixed b h.pos h.sub.le (zero_lt_one.trans h.lower) h.low h.high hg hr y T
  obtain ⟨k,hk,he⟩ := (hp.and (hl.eventually (gt_mem_nhds hh))).exists
  refine lt_of_le_of_lt (gap_tri h.lower.le T _ (part b γ g read k y) _) ?_
  rw [gap_comm a T _ (part b γ g read k y)]
  exact (ENNReal.add_lt_add he (hw hk hy)).trans_eq (ENNReal.add_halves d)

def stencil (b : Scheme a) (γ : ℝ) (g : Test) (read : E → ℝ≥0 → ℝ → ℝ≥0) (N K m : ℕ)
    (x : E) := simple N K m (part b γ g read K x)

theorem small_tail [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (T : ℝ≥0) (ha : 1 ≤ a) {u : ℕ → E → Plane → ℝ} {v : E → Plane → ℝ}
    (hu : ∀ n x, Tendsto (fun y => gap a T (u n y) (u n x)) (𝓝 x) (𝓝 0))
    (hv : ∀ x, Tendsto (fun y => gap a T (v y) (v x)) (𝓝 x) (𝓝 0))
    (hl : ∀ x, Tendsto (fun n => gap a T (u n x) (v x)) atTop (𝓝 0))
    {d η : ℝ≥0∞} (hd : 0 < d) (hη : 0 < η) :
    ∃ n, μ {x | d ≤ gap a T (u n x) (v x)} < η := by
  let A := fun n => {x | d ≤ gap a T (u n x) (v x)}
  have hm (n) : MeasurableSet (A n) := by
    apply IsClosed.measurableSet
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    exact (gap_event ha (hu n x) (hv x) (lt_of_not_ge hx)).mono fun _ hy => not_le.mpr hy
  have ht := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop (A:=(∅ : Set E))
    μ hm (fun x => ?_)
  · rw [measure_empty] at ht
    exact (ht.eventually (gt_mem_nhds hη)).exists
  · filter_upwards [(hl x).eventually (gt_mem_nhds hd)] with i hi
    exact iff_of_false (not_le.mpr hi) (notMem_empty _)

theorem net [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    (b : Scheme a) (h : Admissible a γ) (hg : Good g) (hr : Coords read)
    (N : ℕ) {d η : ℝ≥0∞} (hd : 0 < d) (hη : 0 < η) :
    ∃ K m, μ {x | d ≤ gap a N (target b γ g read x) (stencil b γ g read N K m x)} < η := by
  have hc (n : ℕ) (x : E) := clip_motion b h.pos h.sub.le (zero_lt_one.trans h.lower)
    h.low h.high hg hr x N (tendsto_id (x:=𝓝 x)) (fun _ => n)
  have ht (x) := at_fixed b h.pos h.sub.le (zero_lt_one.trans h.lower) h.low h.high hg hr x N
  have hd' := ENNReal.half_pos hd.ne'
  have hη' := ENNReal.half_pos hη.ne'
  obtain ⟨K,hK⟩ := small_tail μ N h.lower.le (u:=part b γ g read) hc
    (v:=target b γ g read) (fun x => target_cont b h hg hr x N) ht hd' hη'
  obtain ⟨m,hm⟩ := small_tail μ N h.lower.le (u:=stencil b γ g read N K)
    (v:=part b γ g read K) (fun m x => simple_cont b h.pos h.sub.le h.lower.le h.low h.high hg hr x N K m)
    (hc K) (fun x => local_gap b h.pos h.sub.le (zero_lt_one.trans h.lower) hg x
      (part_meas b γ hg hr K x) N) hd' hη'
  refine ⟨K,m,lt_of_le_of_lt (measure_mono ?_) ((measure_union_le ..).trans_lt
    ((ENNReal.add_lt_add hm hK).trans_eq (ENNReal.add_halves η)))⟩
  intro x hx
  by_contra hh
  change d ≤ gap a N (target b γ g read x) (stencil b γ g read N K m x) at hx
  apply not_lt_of_ge hx
  rw [gap_comm]
  exact lt_of_le_of_lt (gap_tri h.lower.le _ _ (part b γ g read K x) _)
    ((ENNReal.add_lt_add (lt_of_not_ge fun h => hh (Or.inl h))
      (lt_of_not_ge fun h => hh (Or.inr h))).trans_eq (ENNReal.add_halves d))
end SHEClosed.Actual.Limit
