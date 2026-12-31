import Group15V2.FinalComp
import Group15V2.Bridge

open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

set_option maxHeartbeats 600000
variable {H : Set ℝ} {d t x r s C M : ℝ} {β : Start} {u : Profile}

/- 1. Measurable spatial reads and explicit bounds up to the terminal time. -/
theorem open_side (side : H = Ioi d ∨ H = Iio d) : IsOpen H := by
  rcases side with rfl|rfl
  · exact isOpen_Ioi
  · exact isOpen_Iio

theorem read_meas {E : Type*} [MeasurableSpace E] (mh : MeasurableSet H) (d : ℝ)
    {T X R : E → ℝ} (mt : Measurable T) (mx : Measurable X) (mr : Measurable R)
    {B : E → Profile} (mb : Measurable (fun q : E × ℝ => B q.1 (R q.1,q.2))) :
    Measurable (fun z => readK H d (T z) (X z) (B z) (R z)) := by
  have mk : Measurable (fun q : E × ℝ => killed H d (T q.1 - R q.1) (X q.1) q.2) :=
    km mh d ((mt.sub mr).comp measurable_fst) (mx.comp measurable_fst) measurable_snd
  exact ((mk.mul mb).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem time_meas (mh : MeasurableSet H) (d t x : ℝ) (mu : Measurable u) :
    Measurable (readK H d t x u) :=
  read_meas (T:=fun _ : ℝ => t) (X:=fun _ => x) (R:=id) (B:=fun _ => u)
    mh d measurable_const measurable_const measurable_id mu

structure Slices (H : Set ℝ) (d t x : ℝ) (u : Profile) (M : ℝ) : Prop where
  side : H = Ioi d ∨ H = Iio d
  meas : Measurable u
  pos : ∀ r, 0 < r → ∀ y, 0 ≤ u (r,y)
  space : ∀ r ∈ Ioo 0 t, Integrable (fun y => killed H d (t-r) x y * u (r,y))
  upper : ∀ r ∈ Ioo 0 t, readK H d t x u r ≤ M

theorem Slices.nonneg (hu : Slices H d t x u M) (hr : r ∈ Ioo 0 t) :
    0 ≤ readK H d t x u r :=
  integral_nonneg fun y => mul_nonneg (killed_bounds hu.side (sub_pos.mpr hr.2) x y).1
    (hu.pos r hr.1 y)

theorem Slices.time (hu : Slices H d t x u M) :
    IntegrableOn (readK H d t x u) (Ioo 0 t) := by
  have hi : IntegrableOn (fun _ => M) (Ioo 0 t) := integrableOn_const (by simp)
  refine hi.mono' (time_meas (open_side hu.side).measurableSet d t x hu.meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_of_nonneg (hu.nonneg hr)]
  exact hu.upper r hr

theorem dominated_slices (side : H = Ioi d ∨ H = Iio d) (mu : Measurable u)
    (pos : ∀ r, 0 < r → ∀ y, 0 ≤ u (r,y))
    (a : ℝ → ℝ → ℝ) (le : ∀ r, 0 < r → ∀ y, u (r,y) ≤ a r y)
    (hi : ∀ r ∈ Ioo 0 t, Integrable (fun y => heatKernel (t-r) (x-y) * a r y) ∧
      (∫ y, heatKernel (t-r) (x-y) * a r y) = M) :
    Slices H d t x u M := by
  have cmp (r) (hr : r ∈ Ioo 0 t) (y) :
      killed H d (t-r) x y * u (r,y) ≤ heatKernel (t-r) (x-y) * a r y :=
    mul_le_mul (killed_bounds side (sub_pos.mpr hr.2) x y).2 (le r hr.1 y)
      (pos r hr.1 y) (heatKernel_nonneg _ _)
  have mem (r) (hr : r ∈ Ioo 0 t) : Integrable (fun y => killed H d (t-r) x y * u (r,y)) := by
    have mk : Measurable (killed H d (t-r) x) := km (open_side side).measurableSet d
      (u:=fun _ : ℝ => t-r) (x:=fun _ => x) (y:=id) measurable_const measurable_const measurable_id
    have m : Measurable (fun y => u (r,y)) := mu.comp (measurable_const.prodMk measurable_id)
    refine (hi r hr).1.mono' (mk.mul m).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (killed_bounds side (sub_pos.mpr hr.2) x y).1 (pos r hr.1 y))]
    exact cmp r hr y
  exact ⟨side,mu,pos,mem,fun r hr =>
    (integral_mono (mem r hr) (hi r hr).1 (cmp r hr)).trans_eq (hi r hr).2⟩

theorem heat_pair (β : Start) (x : ℝ) (hr : r ∈ Ioo 0 t) :
    Integrable (fun y => heatKernel (t-r) (x-y) * HeatStart.evolve β r y) ∧
    (∫ y, heatKernel (t-r) (x-y) * HeatStart.evolve β r y) = HeatStart.evolve β t x := by
  have hp := sub_pos.mpr hr.2
  constructor
  · exact (HeatStart.integrable β hr.1).bdd_mul
      ((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        exact heatKernel_le_at_zero hp _)
  · rw [HeatStart.semigroup β hp hr.1, sub_add_cancel]

def reaction (p : Scheme) (u : Profile) (q : Plane) :=
  cutoff univ p.n p.ξ p.γ q.2 (u q)

def sourceK (p : Scheme) (u : Profile) (q : Plane) :=
  gain univ p.n p.ξ p.γ p.c p.C q.2 (u q)

theorem reaction_meas (p : Scheme) (mu : Measurable u) : Measurable (reaction p u) :=
  (measurable_cutoff MeasurableSet.univ p.n p.ξ p.γ).comp
    (f:=fun q : Plane => (q.2,u q)) (measurable_snd.prodMk mu)

theorem reaction_bounds (p : Scheme) (u : Profile) (q : Plane) :
    reaction p u q ∈ Icc 0 (p.n^p.γ) := by
  have h := cutoff_bounds univ p.radius p.shift.le p.power.1 p.power.2 q.2 (u q)
  refine ⟨h.1,h.2.trans ?_⟩
  by_cases hy : q.2 ∈ Icc (-p.n) p.n
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    exact Real.rpow_nonneg p.radius _

theorem reaction_slices (p : Scheme) (side : H = Ioi d ∨ H = Iio d)
    (t x : ℝ) (mu : Measurable u) :
    Slices H d t x (reaction p u) (p.n^p.γ) := by
  refine dominated_slices side (reaction_meas p mu) (fun r _ y => (reaction_bounds p u (r,y)).1)
    (fun _ _ => p.n^p.γ) (fun r _ y => (reaction_bounds p u (r,y)).2) ?_
  intro r hr
  have hp := sub_pos.mpr hr.2
  refine ⟨(integrable_heatKernel_sub hp x).mul_const _,?_⟩
  rw [integral_mul_const,integral_heatKernel_sub hp,one_mul]

theorem solution_slices (p : Scheme) (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (t x : ℝ) :
    Slices H d t x (solution H d p β) (HeatStart.evolve β t x) := by
  have h {r : ℝ} (hr : 0 < r) (y : ℝ) := positive_order (β:=β) (σ:=β) p hu side hb le_rfl hr y
  exact dominated_slices side ((solve (β:=β) (σ:=β) p hu side hb le_rfl).1)
    (fun _ hr y => (h hr y).1) (HeatStart.evolve β)
    (fun _ hr y => (h hr y).2.trans ((p.mild β).dominated hr y)) (fun _ hr => heat_pair β x hr)

theorem source_meas (p : Scheme) (mu : Measurable u) : Measurable (sourceK p u) :=
  (measurable_const.mul mu).sub (measurable_const.mul (reaction_meas p mu))

theorem source_read (p : Scheme) (hu : Slices H d t x u M) (hr : r ∈ Ioo 0 t) :
    readK H d t x (sourceK p u) r =
      p.C * readK H d t x u r - p.c * readK H d t x (reaction p u) r := by
  have hb := reaction_slices p hu.side t x hu.meas
  unfold readK
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hu.space r hr).const_mul p.C) ((hb.space r hr).const_mul p.c)]
  apply integral_congr_ae
  filter_upwards with y
  unfold sourceK gain reaction
  ring

theorem source_slices (p : Scheme) (hu : Slices H d t x u M) :
    Slices H d t x (sourceK p u) (p.C*M) := by
  have hb := reaction_slices p hu.side t x hu.meas
  refine ⟨hu.side,source_meas p hu.meas,
    fun r hr y => gain_nonneg univ y p.radius p.shift p.power.1 p.power.2 p.drift (gain_bound p)
      (hu.pos r hr y),?_,?_⟩
  · intro r hr
    refine (((hu.space r hr).const_mul p.C).sub ((hb.space r hr).const_mul p.c)).congr ?_
    filter_upwards with y
    rw [Pi.sub_apply]
    unfold sourceK gain reaction
    ring
  · intro r hr
    rw [source_read p hu hr]
    exact (sub_le_self _ (mul_nonneg p.drift (hb.nonneg hr))).trans
      (mul_le_mul_of_nonneg_left (hu.upper r hr) p.Cpos.le)

end Group15V2.Halfline
end

open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

set_option maxHeartbeats 600000
variable {H : Set ℝ} {d t x r s C M : ℝ} {β : Start} {u : Profile}

/- 2. A product integral with initial time 0, source time r < s, and
kernel time t-r. The lag is only extended by 1 where the source vanishes. -/
def lagK (s r : ℝ) := if 0 < r ∧ r < s then s-r else 1

def clipK (C s : ℝ) (u : Profile) (q : Plane) :=
  if 0 < q.1 ∧ q.1 < s then Real.exp (-C*(s-q.1)) * u q else 0

def slab (H : Set ℝ) (d t x C s : ℝ) (u : Profile) (q : Plane) :=
  killed H d (t-q.1) x q.2 * clipK C s u q

theorem clip_meas (C s : ℝ) (mu : Measurable u) : Measurable (clipK C s u) := by
  unfold clipK
  refine Measurable.ite (measurable_fst (measurableSet_Ioo (a:=(0:ℝ)) (b:=s))) ?_ measurable_const
  exact Measurable.mul (by fun_prop) mu

theorem clip_pos (C s : ℝ) (hp : ∀ r, 0 < r → ∀ y, 0 ≤ u (r,y)) (q : Plane) :
    0 < lagK s q.1 ∧ 0 ≤ clipK C s u q := by
  by_cases h : 0 < q.1 ∧ q.1 < s
  · simp only [clipK,lagK,h.1,h.2,and_self,ite_true]
    exact ⟨sub_pos.mpr h.2, mul_nonneg (Real.exp_pos _).le (hp _ h.1 _)⟩
  · simp [clipK,lagK,h]

theorem slab_meas (mh : MeasurableSet H) (d t x C s : ℝ) (mu : Measurable u) :
    Measurable (slab H d t x C s u) := by
  have mk : Measurable (fun q : Plane => killed H d (t-q.1) x q.2) :=
    km mh d ((measurable_const (a:=t)).sub measurable_fst) (measurable_const (a:=x)) measurable_snd
  exact mk.mul (clip_meas C s mu)

theorem slab_nonneg (hu : Slices H d t x u M) (hs : s ≤ t) (C : ℝ) (q : Plane) :
    0 ≤ slab H d t x C s u q := by
  by_cases h : 0 < q.1 ∧ q.1 < s
  · exact mul_nonneg (killed_bounds hu.side (sub_pos.mpr (h.2.trans_le hs)) x q.2).1
      (clip_pos C s hu.pos q).2
  · simp [slab,clipK,h]

theorem slab_row (hu : Slices H d t x u M) (hs : s ≤ t) (C r : ℝ) :
    Integrable (fun y => slab H d t x C s u (r,y)) ∧
    (∫ y, slab H d t x C s u (r,y)) =
      (Ioo 0 s).indicator (fun a => Real.exp (-C*(s-a)) * readK H d t x u a) r := by
  by_cases h : r ∈ Ioo 0 s
  · have e : (fun y => slab H d t x C s u (r,y)) =
        fun y => Real.exp (-C*(s-r)) * (killed H d (t-r) x y * u (r,y)) := by
      funext y
      simp only [slab,clipK,h.1,h.2,and_self,ite_true]
      ring
    rw [e,indicator_of_mem h,integral_const_mul]
    exact ⟨(hu.space r ⟨h.1,h.2.trans_le hs⟩).const_mul _,rfl⟩
  · have h' : ¬ (0 < r ∧ r < s) := h
    rw [indicator_of_notMem h]
    simp [slab,clipK,h']

theorem weighted_time (hu : Slices H d t x u M) (hs : s ≤ t) (hC : 0 ≤ C) :
    IntegrableOn (fun r => Real.exp (-C*(s-r)) * readK H d t x u r) (Ioo 0 s) := by
  have hm := time_meas (open_side hu.side).measurableSet d t x hu.meas
  have hi : IntegrableOn (readK H d t x u) (Ioo 0 s) :=
    hu.time.mono_set (Ioo_subset_Ioo le_rfl hs)
  refine Integrable.mono hi (Measurable.mul (by fun_prop) hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) (sub_nonneg.mpr hr.2.le)))

theorem slab_integrable (hu : Slices H d t x u M) (hs : s ≤ t) (hC : 0 ≤ C) :
    Integrable (slab H d t x C s u) := by
  rw [Measure.volume_eq_prod]
  have hm := slab_meas (open_side hu.side).measurableSet d t x C s hu.meas
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun r => (slab_row hu hs C r).1,?_⟩
  change Integrable (fun r : ℝ => ∫ y : ℝ, ‖slab H d t x C s u (r,y)‖)
  simp_rw [Real.norm_of_nonneg (slab_nonneg hu hs C _),fun r => (slab_row hu hs C r).2]
  exact (weighted_time hu hs hC).integrable_indicator measurableSet_Ioo

theorem slab_integral (hu : Slices H d t x u M) (hs : s ≤ t) (hC : 0 ≤ C) :
    (∫ q, slab H d t x C s u q) =
      ∫ r in Ioo 0 s, Real.exp (-C*(s-r)) * readK H d t x u r := by
  have hi := slab_integrable hu hs hC
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [fun r => (slab_row hu hs C r).2]
  rw [integral_indicator measurableSet_Ioo]

theorem weight_integral (side : H = Ioi d ∨ H = Iio d) (C t x : ℝ) (u : Profile) :
    (∫ q, u q ∂kernel (weight H d C) (t,x)) = ∫ q, slab H d t x C t u q := by
  have mw : Measurable (weight H d C (t,x)) :=
    (weight_meas (open_side side).measurableSet d C).comp
      (f:=fun q : Plane => ((t,x),q)) (measurable_const.prodMk measurable_id)
  have fw : ∀ᵐ q ∂(volume : Measure Plane), weight H d C (t,x) q < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [kernel,integral_withDensity_eq_integral_toReal_smul mw fw]
  apply integral_congr_ae
  filter_upwards with q
  by_cases h : 0 < q.1 ∧ q.1 < t
  · have a := mul_nonneg (Real.exp_pos (-C*(t-q.1))).le
      (killed_bounds side (sub_pos.mpr h.2) x q.2).1
    simp only [weight,slab,clipK,h.1,h.2,and_self,ite_true,ENNReal.toReal_ofReal a,smul_eq_mul]
    ring
  · simp [weight,slab,clipK,h]

theorem slab_transport (hu : Slices H d t x u M) (hs : s < t) (hC : 0 ≤ C) :
    (∫ y, killed H d (t-s) x y * (∫ q, slab H d s y C s u q)) =
      ∫ q, slab H d t x C s u q := by
  have ml : Measurable (fun q : Plane => lagK s q.1) := by
    unfold lagK
    exact Measurable.ite (measurable_fst (measurableSet_Ioo (a:=(0:ℝ)) (b:=s)))
      (measurable_const.sub measurable_fst) measurable_const
  have e (q : Plane) :
      killed H d (t-s+lagK s q.1) x q.2 * clipK C s u q = slab H d t x C s u q := by
    by_cases h : 0 < q.1 ∧ q.1 < s
    · simp only [slab,lagK,h.1,h.2,and_self,ite_true,show t-s+(s-q.1) = t-q.1 by ring]
    · simp [slab,clipK,h]
  have i : Integrable (fun q : Plane => killed H d (t-s+lagK s q.1) x q.2 * clipK C s u q) := by
    simp_rw [e]
    exact slab_integrable hu hs.le hC
  have tr := transport (ν:=(volume : Measure Plane)) (u:=fun q => lagK s q.1) (z:=Prod.snd)
    (f:=clipK C s u) hu.side (sub_pos.mpr hs) ml measurable_snd (clip_meas C s hu.meas)
    (ae_of_all _ (clip_pos C s hu.pos)) x i
  have f (y : ℝ) (q : Plane) :
      killed H d (lagK s q.1) y q.2 * clipK C s u q = slab H d s y C s u q := by
    by_cases h : 0 < q.1 ∧ q.1 < s
    · simp only [slab,lagK,h.1,h.2,and_self,ite_true]
    · simp [slab,clipK,h]
  simp_rw [f,e] at tr
  exact tr

end Group15V2.Halfline
end

open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

set_option maxHeartbeats 600000
variable {H : Set ℝ} {d t x r s C M : ℝ} {β : Start} {u : Profile}

/- 3. Transport the initial measure and the space-time integral separately.
The solution itself is always the one defined by the monotone iteration. -/
def seedK (H : Set ℝ) (d : ℝ) (β : Start) (z : Plane) :=
  ∫ y, killed H d z.1 z.2 y ∂β.toMeasure

theorem seed_slices (side : H = Ioi d ∨ H = Iio d) (β : Start) (t x : ℝ) :
    Slices H d t x (seedK H d β) (HeatStart.evolve β t x) := by
  have m : Measurable (fun q : Plane × ℝ => killed H d q.1.1 q.1.2 q.2) :=
    km (open_side side).measurableSet d measurable_fst.fst measurable_fst.snd measurable_snd
  have mk : Measurable (seedK H d β) :=
    (m.stronglyMeasurable.integral_prod_right' (ν:=β.toMeasure)).measurable
  exact dominated_slices side mk
    (fun _ hr y => (initialOrder (β:=β) (σ:=β) side hr le_rfl y).1) (HeatStart.evolve β)
    (fun _ hr y => (initialOrder (β:=β) (σ:=β) side hr le_rfl y).2)
    (fun _ hr => heat_pair β x hr)

theorem seed_image (d : ℝ) (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H)
    (ht : 0 < t) (hx : x ∈ H) :
    seedK H d β (t,x) = HeatStart.evolve β t x - HeatStart.evolve β t (2*d-x) := by
  rw [seedK,HeatStart.evolve,HeatStart.evolve,← integral_sub (HeatStart.slice_integrable β ht x)
    (HeatStart.slice_integrable β ht (2*d-x))]
  apply integral_congr_ae
  filter_upwards [hb] with y hy
  simp [killed,hx,hy]

theorem start_eq_seed (d C : ℝ) (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H)
    (ht : 0 < t) (x : ℝ) :
    start H d C β (t,x) = Real.exp (-C*t) * seedK H d β (t,x) := by
  by_cases hx : x ∈ H
  · rw [seed_image d hb ht hx]
    simp [start,hx]
  · simp [start,seedK,killed,hx]

theorem seed_transport (side : H = Ioi d ∨ H = Iio d) (β : Start)
    (hs : s ∈ Ioo 0 t) (x : ℝ) :
    (∫ y, killed H d (t-s) x y * seedK H d β (s,y)) = seedK H d β (t,x) := by
  have ht := hs.1.trans hs.2
  have im : Integrable (killed H d t x) β.toMeasure := by
    have mm : Measurable (killed H d t x) :=
      km (open_side side).measurableSet d (u:=fun _ : ℝ => t) (x:=fun _ => x)
        (y:=id) measurable_const measurable_const measurable_id
    refine (HeatStart.slice_integrable β ht x).mono' mm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (killed_bounds side ht x y).1]
    exact (killed_bounds side ht x y).2
  have hi : Integrable (fun y => killed H d (t-s+s) x y * 1) β.toMeasure := by
    simpa only [sub_add_cancel,mul_one] using im
  have tr := transport (ν:=β.toMeasure) (u:=fun _ => s) (z:=id) (f:=fun _ => 1)
    side (sub_pos.mpr hs.2) measurable_const measurable_id measurable_const
    (ae_of_all _ fun _ => ⟨hs.1,zero_le_one⟩) x hi
  simpa only [id_eq,mul_one,sub_add_cancel,seedK] using tr

theorem solution_step (p : Scheme) (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (ht : 0 < t) (x : ℝ) :
    solution H d p β (t,x) = Real.exp (-p.C*t) * seedK H d β (t,x) +
      ∫ q, slab H d t x p.C t (sourceK p (solution H d p β)) q := by
  have e := ((solve (β:=β) (σ:=β) p hu side hb le_rfl).2 (t,x)).2.2
  change solution H d p β (t,x) = start H d p.C β (t,x) +
    ∫ q, sourceK p (solution H d p β) q ∂kernel (weight H d p.C) (t,x) at e
  rw [start_eq_seed d p.C hb ht x,weight_integral side] at e
  exact e

theorem composition (p : Scheme) (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (hs : s ∈ Ioo 0 t) (x : ℝ) :
    readK H d t x (solution H d p β) s = Real.exp (-p.C*s) * seedK H d β (t,x) +
      ∫ q, slab H d t x p.C s (sourceK p (solution H d p β)) q := by
  let v := solution H d p β
  let G := sourceK p v
  let A := fun y => Real.exp (-p.C*s) * (killed H d (t-s) x y * seedK H d β (s,y))
  let B := fun y => killed H d (t-s) x y * (∫ q, slab H d s y p.C s G q)
  have hv := solution_slices p hu side hb t x
  have ha : Integrable A := ((seed_slices side β t x).space s hs).const_mul _
  have e (y : ℝ) : killed H d (t-s) x y * v (s,y) = A y + B y := by
    dsimp only [A,B,G,v]
    rw [solution_step p hu side hb hs.1 y]
    ring
  have hi : Integrable B := by
    refine ((hv.space s hs).sub ha).congr ?_
    filter_upwards with y
    exact (sub_eq_iff_eq_add').2 (e y)
  calc
    _ = ∫ y, A y + B y := integral_congr_ae (ae_of_all _ e)
    _ = (∫ y, A y) + (∫ y, B y) := integral_add ha hi
    _ = _ := by
      unfold A B G v
      rw [integral_const_mul,seed_transport side β hs x,
        slab_transport (source_slices p hv) hs.2 p.Cpos.le]

theorem integrated_source (p : Scheme) (hv : Slices H d t x u M) (hs : s ≤ t) :
    (∫ q, slab H d t x p.C s (sourceK p u) q) =
    ∫ r in Ioo 0 s, Real.exp (-p.C*(s-r)) *
      (p.C * readK H d t x u r - p.c * readK H d t x (reaction p u) r) := by
  rw [slab_integral (source_slices p hv) hs p.Cpos.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [source_read p hv (show r ∈ Ioo 0 t from ⟨hr.1,hr.2.trans_le hs⟩)]

theorem mild_unweighted (p : Scheme) (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (ht : 0 < t) (x : ℝ) :
    solution H d p β (t,x) = seedK H d β (t,x) -
      p.c * ∫ r in Ioo 0 t, readK H d t x (reaction p (solution H d p β)) r := by
  have hv := solution_slices p hu side hb t x
  have hg := reaction_slices p side t x hv.meas
  have mh := (open_side side).measurableSet
  refine remove_rate (c:=p.c) p.Cpos ht (seedK H d β (t,x)) (solution H d p β (t,x))
    (readK H d t x (solution H d p β)) (readK H d t x (reaction p (solution H d p β)))
    hv.time hg.time ?_ ?_ ?_
  · exact (measurable_const.mul (time_meas mh d t x hv.meas)).sub
      (measurable_const.mul (time_meas mh d t x hg.meas))
  · exact (solution_step p hu side hb ht x).trans
      (congrArg (fun w => Real.exp (-p.C*t) * seedK H d β (t,x) + w)
        (integrated_source p hv le_rfl))
  · intro a ha
    exact (composition p hu side hb ha x).trans
      (congrArg (fun w => Real.exp (-p.C*a) * seedK H d β (t,x) + w)
        (integrated_source p hv ha.2.le))

theorem continuous_interior (p : Scheme) (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (ht : 0 < t) (hx : x ∈ H) :
    ContinuousAt (solution H d p β) (t,x) := by
  have mu := (solve (β:=β) (σ:=β) p hu side hb le_rfl).1
  refine inside (open_side side) d β p.n p.ξ p.γ p.c p.radius p.shift p.power mu ?_ ht hx
  intro a ha y hy
  have e := mild_unweighted p hu side hb ha y
  rw [seed_image d hb ha hy] at e
  unfold readK reaction at e
  rw [image_loss (open_side side).measurableSet d p mu a hy] at e
  exact e

end Group15V2.Halfline
end

open MeasureTheory Set Filter Topology Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Group15V2.Halfline

set_option maxHeartbeats 600000
variable {H : Set ℝ} {d t x r s C M : ℝ} {β : Start} {u : Profile}

/- 4. Jointly measurable reads on the very same family, and the original
power coefficient and first moment of the selected marks. -/
abbrev ReadArgs := Start × Plane × ℝ

theorem joint_reads (p : Scheme) (side : H = Ioi d ∨ H = Iio d) :
    Measurable (fun z : ReadArgs =>
      readK H d z.2.1.1 z.2.1.2 (solution H d p z.1) z.2.2) ∧
    Measurable (fun z : ReadArgs =>
      readK H d z.2.1.1 z.2.1.2 (reaction p (solution H d p z.1)) z.2.2) := by
  have oh := open_side side
  have m : Measurable (fun q : ReadArgs × ℝ => solution H d p q.1.1 (q.1.2.2,q.2)) :=
    (measurable_solution (d:=d) p oh).comp
      (f:=fun q : ReadArgs × ℝ => (q.1.1,q.1.2.2,q.2))
      (measurable_fst.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))
  have mb : Measurable (fun q : ReadArgs × ℝ => reaction p (solution H d p q.1.1) (q.1.2.2,q.2)) :=
    (measurable_cutoff MeasurableSet.univ p.n p.ξ p.γ).comp
      (f:=fun q : ReadArgs × ℝ => (q.2,solution H d p q.1.1 (q.1.2.2,q.2)))
      (measurable_snd.prodMk m)
  exact ⟨read_meas (B:=fun z : ReadArgs => solution H d p z.1) oh.measurableSet d
      measurable_snd.fst.fst measurable_snd.fst.snd measurable_snd.snd m,
    read_meas (B:=fun z : ReadArgs => reaction p (solution H d p z.1)) oh.measurableSet d
      measurable_snd.fst.fst measurable_snd.fst.snd measurable_snd.snd mb⟩

theorem read_estimates (p : Scheme) (hu : p.A = univ) (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (t x : ℝ) :
    let v := solution H d p β
    let w := readK H d t x v
    let g := readK H d t x (reaction p v)
    IntegrableOn w (Ioo 0 t) ∧ IntegrableOn g (Ioo 0 t) ∧
    ∀ r ∈ Ioo 0 t, w r ∈ Icc 0 (HeatStart.evolve β t x) ∧ g r ∈ Icc 0 (p.n^p.γ) := by
  have hw := solution_slices p hu side hb t x
  have hg := reaction_slices p side t x hw.meas
  exact ⟨hw.time,hg.time,fun r hr => ⟨⟨hw.nonneg hr,hw.upper r hr⟩,⟨hg.nonneg hr,hg.upper r hr⟩⟩⟩

open SHEClosed.Actual SHEClosed.Actual.Driven

variable {δ : Stable.Index} {n : ℕ} (L : Limit.Layer δ n)
  (hn : 2 ≤ n) {γ : ℝ} (hg : γ ∈ Icc (0:ℝ) 1)

def powerB (α : ℝ) (n : ℕ) (γ y a : ℝ) :=
  (SHEClosed.Conditional.coefficient (.power (α:=α)) γ n y a.toNNReal).toReal

theorem powerB_index (α a γ y z : ℝ) (n : ℕ) :
    powerB α n γ y z = powerB a n γ y z := rfl

theorem actual_reaction (a y : ℝ) :
    let p := powerScheme L hn hg
    cutoff univ p.n p.ξ p.γ y a = powerB δ.val n γ y a := by
  have e := recipe_coeff L (.power (α:=δ.val)) (by omega) hg y a.toNNReal
  change cutoff univ (n:ℝ) (1 / (n:ℝ)) γ y (a.toNNReal : ℝ) = powerB δ.val n γ y a at e
  rw [Real.coe_toNNReal',max_comm a 0] at e
  change cutoff univ (n:ℝ) (1 / (n:ℝ)) γ y a = powerB δ.val n γ y a
  simpa only [cutoff,max_eq_right (le_max_left (0:ℝ) a)] using e

def powerSource (α : ℝ) (n : ℕ) (γ : ℝ) (v : Profile) (q : Plane) :=
  powerB α n γ q.2 (v q)

theorem reaction_eq_power (v : Profile) :
    reaction (powerScheme L hn hg) v = powerSource δ.val n γ v := by
  funext q
  exact actual_reaction L hn hg (v q) q.2

theorem joint_power_reads (side : H = Ioi d ∨ H = Iio d) :
    let v := solution H d (powerScheme L hn hg)
    Measurable (fun z : ReadArgs => readK H d z.2.1.1 z.2.1.2 (v z.1) z.2.2) ∧
    Measurable (fun z : ReadArgs =>
      readK H d z.2.1.1 z.2.1.2 (powerSource δ.val n γ (v z.1)) z.2.2) := by
  have m := joint_reads (powerScheme L hn hg) side
  simp_rw [reaction_eq_power L hn hg] at m
  exact m

theorem power_read_estimates (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (t x : ℝ) :
    let v := solution H d (powerScheme L hn hg) β
    let w := readK H d t x v
    let g := readK H d t x (powerSource δ.val n γ v)
    IntegrableOn w (Ioo 0 t) ∧ IntegrableOn g (Ioo 0 t) ∧
    ∀ r ∈ Ioo 0 t, w r ∈ Icc 0 (HeatStart.evolve β t x) ∧
      g r ∈ Icc 0 ((n:ℝ)^γ) := by
  have h := read_estimates (powerScheme L hn hg) rfl side hb t x
  simp_rw [reaction_eq_power L hn hg] at h
  exact h

theorem power_mild (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂β.toMeasure, y ∈ H) (ht : 0 < t) (x : ℝ) :
    let v := solution H d (powerScheme L hn hg) β
    v (t,x) = (∫ y, killed H d t x y ∂β.toMeasure) -
      mean L * ∫ r in Ioo 0 t, ∫ y, killed H d (t-r) x y * powerB δ.val n γ y (v (r,y)) := by
  have h := mild_unweighted (powerScheme L hn hg) rfl side hb ht x
  rw [reaction_eq_power L hn hg] at h
  exact h

/-- Both orientations, the endpoint included in the zero extension,
all supported starts (including zero), with one density independent of σ. -/
theorem halfline_absorption_order (side : H = Ioi d ∨ H = Iio d) :
    let p := powerScheme L hn hg
    let v := solution H d p
    Measurable (Function.uncurry v) ∧
      ∀ β : Start, (∀ᵐ y ∂β.toMeasure, y ∈ H) → ∀ t : ℝ, 0 < t →
        Integrable (fun x => v β (t,x)) ∧
        (∫ x, v β (t,x)) ≤ β.toMeasure.real H ∧
        ∀ x : ℝ, 0 ≤ v β (t,x) ∧
          (x ∉ H → v β (t,x) = 0) ∧
          (x ∈ H → ContinuousAt (v β) (t,x)) ∧
          (∀ σ : Start, β.toMeasure ≤ σ.toMeasure → v β (t,x) ≤ p.flow σ t x) ∧
          v β (t,x) = (∫ y, killed H d t x y ∂β.toMeasure) -
            mean L * ∫ r in Ioo 0 t, ∫ y, killed H d (t-r) x y * powerB δ.val n γ y (v β (r,y)) := by
  have h := power_comparison L hn hg side
  refine ⟨h.1,?_⟩
  intro μ hμ a ha
  have hmass : μ.toMeasure.real univ = μ.toMeasure.real H := by
    apply measureReal_congr
    filter_upwards [hμ] with y hy
    exact ⟨fun _ => hy,fun _ => mem_univ y⟩
  obtain ⟨hi,hm,hx⟩ := h.2 μ hμ a ha
  exact ⟨hi,hm.trans_eq hmass,fun y => ⟨(hx y).1,(hx y).2.1,
    fun hy => continuous_interior (powerScheme L hn hg) rfl side hμ ha hy,
    (hx y).2.2,power_mild L hn hg side hμ ha y⟩⟩

end Group15V2.Halfline
end

#check @Group15V2.Halfline.read_meas
#print axioms Group15V2.Halfline.read_meas
#check @Group15V2.Halfline.time_meas
#print axioms Group15V2.Halfline.time_meas
#check @Group15V2.Halfline.solution_slices
#print axioms Group15V2.Halfline.solution_slices
#check @Group15V2.Halfline.reaction_slices
#print axioms Group15V2.Halfline.reaction_slices
#check @Group15V2.Halfline.source_slices
#print axioms Group15V2.Halfline.source_slices
#check @Group15V2.Halfline.slab_integrable
#print axioms Group15V2.Halfline.slab_integrable
#check @Group15V2.Halfline.slab_integral
#print axioms Group15V2.Halfline.slab_integral
#check @Group15V2.Halfline.weight_integral
#print axioms Group15V2.Halfline.weight_integral
#check @Group15V2.Halfline.slab_transport
#print axioms Group15V2.Halfline.slab_transport
#check @Group15V2.Halfline.seed_transport
#print axioms Group15V2.Halfline.seed_transport
#check @Group15V2.Halfline.solution_step
#print axioms Group15V2.Halfline.solution_step
#check @Group15V2.Halfline.composition
#print axioms Group15V2.Halfline.composition
#check @Group15V2.Halfline.integrated_source
#print axioms Group15V2.Halfline.integrated_source
#check @Group15V2.Halfline.mild_unweighted
#print axioms Group15V2.Halfline.mild_unweighted
#check @Group15V2.Halfline.continuous_interior
#print axioms Group15V2.Halfline.continuous_interior
#check @Group15V2.Halfline.joint_reads
#print axioms Group15V2.Halfline.joint_reads
#check @Group15V2.Halfline.read_estimates
#print axioms Group15V2.Halfline.read_estimates
#check @Group15V2.Halfline.powerB_index
#print axioms Group15V2.Halfline.powerB_index
#check @Group15V2.Halfline.actual_reaction
#print axioms Group15V2.Halfline.actual_reaction
#check @Group15V2.Halfline.power_mild
#print axioms Group15V2.Halfline.power_mild
#check @Group15V2.Halfline.halfline_absorption_order
#print axioms Group15V2.Halfline.halfline_absorption_order
#check @Group15V2.Halfline.reaction_eq_power
#print axioms Group15V2.Halfline.reaction_eq_power
#check @Group15V2.Halfline.joint_power_reads
#print axioms Group15V2.Halfline.joint_power_reads
#check @Group15V2.Halfline.power_read_estimates
#print axioms Group15V2.Halfline.power_read_estimates
