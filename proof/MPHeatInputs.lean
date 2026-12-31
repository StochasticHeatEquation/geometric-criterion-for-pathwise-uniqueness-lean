import L13Split14

/- Common partitions for the actual stopped heat coefficients.
   The coefficient is read through the predictable scalar representative.
   Limits in Time P are formed using nested almost-everywhere statements.
   No joint regularity of a selected representative of X is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv AnyRank.Stability
namespace OrderChain.StabilityB.Bridge
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof)
open OrderChain.Rank (H)
open OrderChain.Spatial (heat heat_meas)
open OrderChain.Smooth (Frame)
open AnyRank.Caps.Channel (spatialProfile)
open AnyRank.Caps (Inputs asRow asRow_meas asRow_eq input_completion inputs_limit stopped_bound)
open AnyRank (Profile represents)
open AnyRank.Refinement (Time Random Sample slab slab_ae)
open AnyRank.Discrete (Mesh)
open AnyRank.Innovations (Partition active index selected)
set_option maxHeartbeats 1400000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

namespace HeatApprox

/- Vector-valued version of the delayed differentiation estimate. -/
section Mean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def back (f : ℝ → E) (s d : ℝ) : E :=
  d⁻¹ • ∫ r in Ioc (s-d) s, f r

lemma back_le {f : ℝ → E} {B d : ℝ} (hb : ∀ r, ‖f r‖ ≤ B) (s : ℝ) (hd : 0 < d) :
    ‖back f s d‖ ≤ B := by
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Ioc (s-d) s) (f:=f) (C:=B)
    measure_Ioc_lt_top (fun r _ => hb r)
  rw [Real.volume_real_Ioc,sub_sub_cancel,max_eq_left hd.le] at h
  rw [back,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
    mul_comm,← div_eq_mul_inv,div_le_iff₀ hd]
  exact h

lemma back_limit {f : ℝ → E} {r : ℝ} {s d : ℕ → ℝ}
    (hl : LocallyIntegrable f volume)
    (ha : HasDerivAt (fun x => ∫ t in (0:ℝ)..x, f t) (f r) r)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ n, 0 < d n) (hs : ∀ n, |s n-r| ≤ d n) :
    Tendsto (fun n => back f (s n) (d n)) atTop (𝓝 (f r)) := by
  let G := fun x => ∫ t in (0:ℝ)..x, f t
  let err := fun x => G x - G r - (x-r) • f r
  have hi (b : ℝ) : IntervalIntegrable f volume 0 b :=
    intervalIntegrable_iff.mpr <|
      (hl.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have ht := AnyRank.Delayed.approach hd hs
  have ht' := ht.sub hd
  rw [sub_zero] at ht'
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h0 : 0 < ε/4 := by positivity
  have he : ∀ᶠ x in 𝓝 r, ‖err x‖ ≤ ε/4 * |x-r| := (hasDerivAt_iff_isLittleO.mp ha).def h0
  filter_upwards [ht.eventually he,ht'.eventually he] with n hn hn'
  have h1 := hp n
  have h2 : |s n - d n - r| ≤ 2 * d n := by
    rw [sub_right_comm]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos h1]
    exact (add_le_add_left (hs n) _).trans (by ring_nf; exact le_rfl)
  have herr : err (s n) - err (s n-d n) =
      (G (s n) - G (s n-d n)) - d n • f r := by
    unfold err
    rw [show s n - d n - r = s n - r - d n by ring,sub_smul (s n-r) (d n)]
    abel
  have eq : back f (s n) (d n) - f r = (d n)⁻¹ • (err (s n) - err (s n-d n)) := by
    rw [back,← intervalIntegral.integral_of_le (sub_le_self _ h1.le),
      ← intervalIntegral.integral_interval_sub_left (hi (s n)) (hi (s n-d n)),
      herr]
    simp only [G,smul_sub,smul_smul,inv_mul_cancel₀ h1.ne',one_smul]
  rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h1),
    mul_comm,← div_eq_mul_inv,div_lt_iff₀ h1]
  refine (norm_sub_le _ _).trans_lt ?_
  refine (add_le_add (hn.trans (mul_le_mul_of_nonneg_left (hs n) h0.le))
    (hn'.trans (mul_le_mul_of_nonneg_left h2 h0.le))).trans_lt ?_
  nlinarith [mul_pos hε h1]
end Mean

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {R : Profile} {t T : ℝ≥0} {B : ℝ}

/-- For a deterministic left endpoint, the entire past restriction is
    measurable with respect to its past sigma algebra and Borel time. -/
def History (F : Filtration ℝ≥0 m) (f : Ω → ℝ → H) : Prop :=
  ∀ s : ℝ, Measurable[(F s.toNNReal).prod (borel ℝ)]
    (fun p : Ω × ℝ => (Iic s).indicator (f p.1) p.2)

def Within (t : ℝ≥0) (f : Ω → ℝ → H) : Prop :=
  ∀ ω r, r ∉ Ioc (0:ℝ) (t:ℝ) → f ω r = 0

variable {f : Ω → ℝ → H}

lemma History.joint (hh : History F f) (hu : Within t f) :
    Measurable (Function.uncurry f) := by
  have e : Function.uncurry f =
      fun p : Ω × ℝ => (Iic (t:ℝ)).indicator (f p.1) p.2 := by
    funext p
    by_cases h : p.2 ∈ Iic (t:ℝ)
    · exact (indicator_of_mem h _).symm
    rw [indicator_of_notMem h]
    exact hu p.1 p.2 fun a => h a.2
  rw [e]
  exact (hh t).mono (MeasurableSpace.prod_mono (F.le _) le_rfl) le_rfl

lemma History.left (hh : History F f) (s d : ℝ) :
    Measurable[F s.toNNReal] (fun ω => back (f ω) s d) := by
  have eq : (fun ω => back (f ω) s d) = fun ω =>
      d⁻¹ • ∫ r in Ioc (s-d) s, (Iic s).indicator (f ω) r := by
    funext ω
    unfold back
    apply congrArg (fun x : H => d⁻¹ • x)
    apply setIntegral_congr_fun measurableSet_Ioc
    exact fun r hr => (indicator_of_mem (show r ∈ Iic s from hr.2) _).symm
  rw [eq]
  have hp := hh s
  let _ : MeasurableSpace Ω := F s.toNNReal
  exact (show Measurable (fun _ : Ω => d⁻¹) from measurable_const).smul
    (hp.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (s-d) s))).measurable


/-- One deterministic partition per n for every coordinate. The record
    stores only the grid properties used below. -/
structure Nodes (P : Measure Ω) (t : ℝ≥0) where
  q : Mesh P
  partition : Partition q
  horizon : q.horizon = (t:ℝ)
  mono : ∀ n, Monotone (q.time n)
  pos : ∀ n, 0 < q.step n

namespace Nodes
variable (g : Nodes P t)

def series (f : Ω → ℝ → H) (n : ℕ) (p : ℝ × Ω) : H :=
  ∑ j ∈ Finset.range (g.q.N n),
    (Ioc (g.q.time n j) (g.q.time n (j+1))).indicator
      (fun _ => back (f p.2) (g.q.time n j) (g.q.step n)) p.1

lemma inside (n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 g.q.horizon) (ω : Ω) :
    g.series f n (r,ω) =
      back (f ω) (g.q.time n (index g.q n r)) (g.q.step n) := by
  have hu := selected g.partition n hr
  rw [series,Finset.sum_eq_single (index g.q n r)]
  · exact indicator_of_mem hu.2 _
  · intro j hj hne
    exact indicator_of_notMem (show r ∉ Ioc (g.q.time n j) (g.q.time n (j+1)) from
      fun h' => hne (AnyRank.Innovations.active_unique ⟨Finset.mem_range.mp hj,h'⟩ hu)) _
  exact fun hn => (hn (Finset.mem_range.mpr hu.1)).elim

lemma outside (n : ℕ) {r : ℝ} (hr : r ∉ Ioc 0 g.q.horizon) (ω : Ω) :
    g.series f n (r,ω) = 0 := by
  unfold series
  apply Finset.sum_eq_zero
  intro j _
  apply indicator_of_notMem
  exact fun h' => hr (Ioc_subset_Ioc (g.q.grid.mem n j).1 (g.q.grid.mem n (j+1)).2 h')

lemma series_meas (hh : History F f) (n : ℕ) : Measurable (g.series f n) := by
  unfold series
  apply Finset.measurable_fun_sum
  intro j _
  have ha := (hh.left (g.q.time n j) (g.q.step n)).mono (F.le _) le_rfl
  exact (ha.comp (measurable_snd (α:=ℝ))).indicator
    (measurable_fst (measurableSet_Ioc (a:=g.q.time n j) (b:=g.q.time n (j+1))))

lemma series_bound (hb : ∀ ω r, ‖f ω r‖ ≤ B) (n : ℕ) (r : ℝ) (ω : Ω) :
    ‖g.series f n (r,ω)‖ ^ 2 ≤ (Ioc 0 g.q.horizon).indicator (fun _ => B^2) r := by
  by_cases hr : r ∈ Ioc 0 g.q.horizon
  · rw [g.inside n hr ω,indicator_of_mem hr]
    exact pow_le_pow_left₀ (norm_nonneg _) (back_le (hb ω) _ (g.pos n)) _
  rw [g.outside n hr ω,indicator_of_notMem hr,norm_zero]
  norm_num

lemma series_limit [IsProbabilityMeasure P] (hh : History F f) (hu : Within t f) (hb : ∀ ω r, ‖f ω r‖ ≤ B) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, Tendsto (fun n => g.series f n (r,ω)) atTop (𝓝 (f ω r)) := by
  have mf := hh.joint hu
  have hZ : Measurable (fun p : ℝ × Ω => f p.2 p.1) :=
    mf.comp (measurable_snd.prodMk measurable_fst)
  have hm : MeasurableSet {p : ℝ × Ω |
      Tendsto (fun n => g.series f n p) atTop (𝓝 (f p.2 p.1))} :=
    measurableSet_tendsto_fun (g.series_meas hh) hZ
  apply (Measure.ae_ae_comm (p:=fun r ω =>
    Tendsto (fun n => g.series f n (r,ω)) atTop (𝓝 (f ω r))) hm).mpr
  refine ae_of_all _ fun ω => ?_
  have mω : Measurable (f ω) := mf.comp (measurable_const.prodMk measurable_id)
  have hl : LocallyIntegrable (f ω) volume :=
    (locallyIntegrable_const B).mono mω.aestronglyMeasurable (ae_of_all _ fun r =>
      (hb ω r).trans (le_abs_self _))
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hl] with r hr
  by_cases h : r ∈ Ioc 0 g.q.horizon
  · have ha := back_limit (s:=fun n => g.q.time n (index g.q n r)) hl (hr 0)
      g.q.grid.small g.pos (fun n => AnyRank.Delayed.near_node g.partition n h)
    exact ha.congr' (Eventually.of_forall fun n => (g.inside (f:=f) n h ω).symm)
  rw [hu ω r (by rwa [← g.horizon])]
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (g.outside (f:=f) n h ω).symm)

variable [IsProbabilityMeasure P]
variable {Y : Fin R.width → Ω → ℝ → H}

/-- The same sample carries all channels. Its left value is an integral
    over a deterministic interval ending at the left node. -/
def steps (hh : ∀ i, History F (Y i)) (hb : ∀ i ω r, ‖Y i ω r‖ ≤ B) (n : ℕ) :
    Sample R P F 0 t where
  N := g.q.N n
  time := fun j => (g.q.time n j).toNNReal
  mono := fun _ _ h => Real.toNNReal_mono (g.mono n h)
  first := g.partition.start n
  last := by
    have h := g.partition.stop n
    rw [g.horizon,Real.toNNReal_coe] at h
    exact h
  b j i ω := back (Y i ω) (g.q.time n j) (g.q.step n)
  adapted j i := (hh i).left _ _
  mem j i := by
    have hm := ((hh i).left (g.q.time n j) (g.q.step n)).mono (F.le _) le_rfl
    exact MemLp.of_bound hm.aestronglyMeasurable B
      (ae_of_all _ fun ω => back_le (hb i ω) _ (g.pos n))

lemma steps_read (hh : ∀ i, History F (Y i)) (hb : ∀ i ω r, ‖Y i ω r‖ ≤ B) (n : ℕ)
    (i : Fin R.width) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P,
      AnyRank.Refinement.input (g.steps (R:=R) hh hb n) i r ω = g.series (Y i) n (r,ω) := by
  let p := g.steps (R:=R) hh hb n
  let x := fun j => (p.mem j i).toLp _
  let y := fun j => slab (p.time j) (p.time (j+1)) (x j)
  have ht (j : ℕ) : (p.time j : ℝ) = g.q.time n j :=
    Real.coe_toNNReal _ (g.q.grid.mem n j).1
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range p.N) y,
    ae_all_iff.mpr fun j => slab_ae (p.time j) (p.time (j+1)) (x j)] with r he ha
  change ∀ᵐ ω ∂P, (∑ j ∈ Finset.range p.N, y j) r ω = g.series (Y i) n (r,ω)
  rw [he]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range p.N) (fun j => y j r),
    ae_all_iff.mpr fun j => (p.mem j i).coeFn_toLp,Lp.coeFn_zero H 2 P] with ω h hw hz
  rw [h]
  unfold series
  apply Finset.sum_congr (show Finset.range p.N = Finset.range (g.q.N n) from rfl)
  intro j _
  have hj : y j r = (Ioc (g.q.time n j) (g.q.time n (j+1))).indicator (fun _ => x j) r := by
    have h' := ha j
    rw [ht,ht] at h'
    exact h'
  rw [hj]
  by_cases h' : r ∈ Ioc (g.q.time n j) (g.q.time n (j+1))
  · rw [indicator_of_mem h',indicator_of_mem h']
    exact hw j
  rw [indicator_of_notMem h',indicator_of_notMem h']
  exact hz



include g in
lemma bounded_inputs (hh : ∀ i, History F (Y i)) (hu : ∀ i, Within t (Y i))
    (hb : ∀ i ω r, ‖Y i ω r‖ ≤ B) :
    ∃ c : Fin R.width → Time P,
      (∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P] fun ω => Y i ω r) ∧
      Inputs (R:=R) F t c := by
  let u := fun n => AnyRank.Refinement.input (g.steps (R:=R) hh hb n)
  let M := (Ioc (0:ℝ) g.q.horizon).indicator (fun _ => B^2)
  have hM : Integrable M volume := by
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  have hlim (i : Fin R.width) : ∃ c : Time P,
      Tendsto (fun n => u n i) atTop (𝓝 c) ∧
      ∀ᵐ r ∂volume, ⇑(c r) =ᵐ[P] fun ω => Y i ω r := by
    refine input_completion (M:=fun r (_ : Ω) => M r)
      (ae_of_all _ fun _ => integrable_const _) ?_ ?_ ?_
    · simpa using hM
    · intro n
      filter_upwards [g.steps_read (R:=R) hh hb n i] with r hr
      filter_upwards [hr] with ω hw
      change ‖AnyRank.Refinement.input (g.steps (R:=R) hh hb n) i r ω‖ ^ 2 ≤ M r
      rw [hw]
      exact g.series_bound (hb i) n r ω
    filter_upwards [g.series_limit (hh i) (hu i) (hb i),
      ae_all_iff.mpr fun n => g.steps_read (R:=R) hh hb n i] with r hr he
    filter_upwards [hr,ae_all_iff.mpr he] with ω hy hw
    exact hy.congr' (Eventually.of_forall fun n => (hw n).symm)
  choose c hc hrep using hlim
  refine ⟨c,hrep,?_⟩
  exact mem_closure_of_tendsto (tendsto_pi_nhds.mpr hc)
    (Eventually.of_forall fun n => ⟨g.steps (R:=R) hh hb n,rfl⟩)

def chop (n : ℕ) (x : H) : H := if ‖x‖ ≤ (n:ℝ) then x else 0

lemma chop_bound (n : ℕ) (x : H) : ‖chop n x‖ ≤ (n:ℝ) := by
  unfold chop
  split
  · assumption
  rw [norm_zero]
  positivity

lemma chop_le (n : ℕ) (x : H) : ‖chop n x‖ ≤ ‖x‖ := by
  unfold chop
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

lemma chop_history (n : ℕ) (hh : History F f) : History F (fun ω r => chop n (f ω r)) := by
  have hm : Measurable (chop n) :=
    Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
      measurable_id measurable_const
  intro s
  have he : (fun p : Ω × ℝ => (Iic s).indicator (fun r => chop n (f p.1 r)) p.2) =
      (chop n) ∘ (fun p : Ω × ℝ => (Iic s).indicator (f p.1) p.2) := by
    funext p
    by_cases h : p.2 ∈ Iic s
    · simp only [Function.comp_apply,indicator_of_mem h]
    rw [Function.comp_apply,indicator_of_notMem h,indicator_of_notMem h]
    simp [chop]
  rw [he]
  exact hm.comp (hh s)

omit m in
lemma chop_within (n : ℕ) (hu : Within t f) : Within t (fun ω r => chop n (f ω r)) := by
  intro ω r hr
  simp [hu ω r hr,chop]

variable [F.IsComplete P] [F.IsRightContinuous]

/- First close the family of common samples at each cutoff. Then take a
    second limit under the single integrable energy envelope. -/
include g in
lemma complete (hh : ∀ i, History F (Y i)) (hu : ∀ i, Within t (Y i))
    {M : ℝ × Ω → ℝ} (hm : Integrable M (volume.prod P))
    (hb : ∀ i, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ‖Y i ω r‖ ^ 2 ≤ M (r,ω)) :
    ∃ c : Fin R.width → Time P,
      (∀ i, ∀ᵐ r ∂volume, ⇑(c i r) =ᵐ[P] fun ω => Y i ω r) ∧
      Inputs (R:=R) F t c := by
  let Z := fun n i ω r => chop n (Y i ω r)
  have he (n : ℕ) := g.bounded_inputs (R:=R) (Y:=Z n) (B:=(n:ℝ))
    (fun i => chop_history n (hh i)) (fun i => chop_within n (hu i))
    (fun i ω r => chop_bound n (Y i ω r))
  choose a ha hi using he
  have hlim (i : Fin R.width) : ∃ d : Time P,
      Tendsto (fun n => a n i) atTop (𝓝 d) ∧
      ∀ᵐ r ∂volume, ⇑(d r) =ᵐ[P] fun ω => Y i ω r := by
    refine input_completion (M:=fun r ω => M (r,ω))
      ((integrable_prod_iff hm.aestronglyMeasurable).mp hm).1 hm.integral_prod_left ?_ ?_
    · intro n
      filter_upwards [ha n i,hb i] with r hr hb'
      filter_upwards [hr,hb'] with ω hw hw'
      rw [hw]
      exact (pow_le_pow_left₀ (norm_nonneg _) (chop_le n (Y i ω r)) 2).trans hw'
    filter_upwards [ae_all_iff.mpr fun n => ha n i] with r hr
    filter_upwards [ae_all_iff.mpr hr] with ω hw
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop ‖Y i ω r‖)] with n hn
    rw [hw n]
    simp only [Z,chop,ite_eq_left hn]
  choose d hd he' using hlim
  exact ⟨d,he',inputs_limit (R:=R) hi hd⟩

end Nodes


variable {δ : Domain} {b v : ScalarField Ω} {X : ℝ≥0 → Ω → H} {U : Set ℝ} {L : ℝ}

/-- Use the predictable scalar field to read a jointly measurable H row.
    The original H process will be restored in the nested a.e. statement. -/
def canonical (R : Profile) (hδ : ValidDomain δ) (b v : ScalarField Ω) (t : ℝ≥0)
    (i : Fin R.width) (ω : Ω) (r : ℝ) : H :=
  AnyRank.Innovations.integrand R (domProof δ hδ) b
    (fun s ω => asRow (v s ω)) 0 t i r ω

omit m in
lemma support (R : Profile) (hδ : ValidDomain δ) (b v : ScalarField Ω) (t : ℝ≥0)
    (i : Fin R.width) : Within t (canonical R hδ b v t i) := by
  intro ω r hr
  rw [canonical,AnyRank.Innovations.integrand,ite_eq_right
    (show r ∉ Ioc ((0:ℝ≥0):ℝ) (t:ℝ) from hr)]

lemma agrees (R : Profile) (hδ : ValidDomain δ) (b : ScalarField Ω)
    (hX : represents P T X v) (ht : t ≤ T) (i : Fin R.width) :
    ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, canonical R hδ b v t i ω r =
      AnyRank.Innovations.integrand R (domProof δ hδ) b X 0 t i r ω := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hX] with r hr
  by_cases hi : r ∈ Ioc ((0:ℝ≥0):ℝ) (t:ℝ)
  · filter_upwards [hr ⟨hi.1,hi.2.trans (NNReal.coe_le_coe.mpr ht)⟩] with ω hw
    simp only [canonical,AnyRank.Innovations.integrand,asRow_eq hw]
  filter_upwards with ω
  simp only [canonical,AnyRank.Innovations.integrand,ite_eq_right hi]

lemma history (R : Profile) (hδ : ValidDomain δ) (hb : Multiplier F U b L)
    (hv : PredictableField F v) (t : ℝ≥0) (i : Fin R.width) :
    History F (canonical R hδ b v t i) := by
  intro s
  have hv' := AnyRank.Delayed.past hv s
  have hb' := AnyRank.Delayed.past hb.pred s
  obtain ⟨A,ha,hA⟩ := R.uniform
  have hl := hb.nonneg
  have ble (r ω y) : |b r ω y| ≤ L := by
    simpa only [Real.norm_eq_abs] using hb.bound r ω y
  let _ : MeasurableSpace Ω := F s.toNNReal
  let z := fun p : Ω × ℝ => min p.2.toNNReal s.toNNReal
  let V := fun p : Ω × ℝ => asRow (v (z p) p.1)
  have mv : Measurable V := asRow_meas (v:=fun p : Ω × ℝ => v (z p) p.1)
    (hv'.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))
  let G := fun (p : Ω × ℝ) (y : ℝ) => √2 * b (z p) p.1 y * R.e i y
  have mb : Measurable (fun p : (Ω × ℝ) × ℝ => b (z p.1) p.1.1 p.2) :=
    hb'.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  have mg : Measurable (Function.uncurry G) :=
    (measurable_const.mul mb).mul ((R.meas i).comp measurable_snd)
  have bound (p : Ω × ℝ) (y : ℝ) : |G p y| ≤ √2 * L * A := by
    unfold G
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (ble (z p) p.1 y) (Real.sqrt_nonneg _))
      (hA i y) (abs_nonneg _) (by positivity)
  have act := OrderChain.Spatial.measurable_act (G:=G) mg
    (by positivity : 0 ≤ √2 * L * A) bound mv
  have mt : Measurable (fun p : Ω × ℝ => p.2.toNNReal) :=
    measurable_real_toNNReal.comp measurable_snd
  have hm := heat_meas (domProof δ hδ) t mt act
  let S := {p : Ω × ℝ | p.2 ∈ Iic s ∩ Ioc ((0:ℝ≥0):ℝ) (t:ℝ)}
  have ms : MeasurableSet S := measurable_snd (measurableSet_Iic.inter measurableSet_Ioc)
  have eq : (fun p : Ω × ℝ => (Iic s).indicator (canonical R hδ b v t i p.1) p.2) =
      S.indicator (fun p : Ω × ℝ =>
        heat (domProof δ hδ) p.2.toNNReal t (OrderChain.Rank.act (G p) (V p))) := by
    funext p
    by_cases h : p.2 ∈ Iic s
    · rw [indicator_of_mem h]
      by_cases h' : p.2 ∈ Ioc ((0:ℝ≥0):ℝ) (t:ℝ)
      · rw [indicator_of_mem (show p ∈ S from ⟨h,h'⟩),canonical,
          AnyRank.Innovations.integrand,ite_eq_left h']
        simp only [G,V,z,min_eq_left (Real.toNNReal_mono (show p.2 ≤ s from h))]
      rw [indicator_of_notMem (show p ∉ S from fun x => h' x.2),canonical,
        AnyRank.Innovations.integrand,ite_eq_right h']
    rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ S from fun x => h x.1)]
  rw [eq]
  exact hm.indicator ms

end HeatApprox

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- The actual stopped heat coefficient for each channel admits common
    adapted partitions at every deterministic horizon, including zero. -/
theorem heatInputs (a : Frame) (P : Measure Ω) (F : Filtration ℝ≥0 m)
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] :
    HeatInputs a P F := by
  intro T δ hδ U L b v X σ n hb hv hX hσ hn t ht
  let R := spatialProfile a
  let B := stopField (liftTime σ) b
  have hB : Multiplier F U B L := AnyRank.Caps.multiplier hb hσ
  obtain ⟨M,hM⟩ := stopped_bound R hδ hb hv.pred hX hσ hn
  let Y := HeatApprox.canonical R hδ B v t
  have ha := HeatApprox.agrees R hδ B hX ht
  have bd (s ω y) : |B s ω y| ≤ L := by
    simpa only [Real.norm_eq_abs] using hB.bound s ω y
  let g : HeatApprox.Nodes P t :=
    { q := AnyRank.Delayed.mesh P t hB.pred hB.nonneg bd
      partition := AnyRank.Delayed.partition P t hB.pred hB.nonneg bd
      horizon := rfl
      mono := fun j => monotone_nat_of_le_succ (AnyRank.Delayed.mono t.coe_nonneg j)
      pos := AnyRank.Delayed.pos t.coe_nonneg }
  have bound (i : Fin R.width) :
      ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ‖Y i ω r‖ ^ 2 ≤ M (r,ω) := by
    filter_upwards [ha i,hM.2 t ht i] with r hr hm
    filter_upwards [hr,hm] with ω hw h
    unfold Y
    rw [hw]
    exact h
  obtain ⟨c,hc,hi⟩ := g.complete (R:=R) (Y:=Y)
    (HeatApprox.history R hδ hB hv.pred t) (HeatApprox.support R hδ B v t) hM.1 bound
  refine ⟨c,?_,hi⟩
  intro i
  filter_upwards [hc i,ha i] with r hr he
  exact hr.trans he

end OrderChain.StabilityB.Bridge
#check @OrderChain.StabilityB.Bridge.heatInputs
#print axioms OrderChain.StabilityB.Bridge.heatInputs
