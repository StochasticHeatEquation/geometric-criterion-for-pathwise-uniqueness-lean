import Group21.K2Fresh
import SchemeChannels

open MeasureTheory MeasurableSpace Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2.FilteredPlane.Raw
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open Group17.StableArray SHEClosed.Actual.PathSpace.Group08
open scoped SHEClosed.Actual.Tight

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {k : ℕ}

/-- Attach the one deterministic mark. No extra randomness is added. -/
def attach (k : ℕ) : Plane → Point := Prod.map Real.toNNReal (fun y => (y,1/(k:ℝ)))

theorem attach_meas (k : ℕ) : Measurable (attach k) :=
  measurable_real_toNNReal.prodMap (measurable_id.prodMk measurable_const)

def rate (k : ℕ) : Measure Point :=
  ((volume : Measure ℝ).comap NNReal.toReal).prod
    (volume.prod (ENNReal.ofReal (2*(k:ℝ)^2) • Measure.dirac (1/(k:ℝ))))

def planarRate (k : ℕ) : Measure Plane :=
  ENNReal.ofReal (2*(k:ℝ)^2) • planeArea

theorem rate_eq (k : ℕ) : rate k = (planarRate k).map (attach k) := by
  have e := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have ht : ((volume : Measure ℝ).restrict (Ioi 0)).map Real.toNNReal =
      (volume : Measure ℝ).comap NNReal.toReal := by
    have hm : ((volume : Measure ℝ).comap NNReal.toReal).map NNReal.toReal =
        volume.restrict (Ioi (0:ℝ)) := by
      rw [e.map_comap,NNReal.range_coe]
      exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
    rw [← hm,Measure.map_map measurable_real_toNNReal measurable_coe_nnreal_real,
      show Real.toNNReal ∘ NNReal.toReal = id from funext fun t => by simp,Measure.map_id]
  have hy : Measurable (fun y : ℝ => (y,1/(k:ℝ))) := measurable_id.prodMk measurable_const
  rw [rate,planarRate,planeArea,attach,Measure.map_smul,← Measure.map_prod_map _ _
    measurable_real_toNNReal hy,ht,Measure.prod_smul_right,Measure.prod_smul_right,
    Measure.prod_dirac]
  exact (attach_meas k).aemeasurable

variable (D : Raw P F k)

def points (ω : Ω) : Measure Point := (D.N ω).map (attach k)

theorem points_eval {A : Set Point} (ha : MeasurableSet A) :
    Measurable (fun ω => D.points ω A) := by
  simp only [points,Measure.map_apply (attach_meas k) ha]
  exact D.eval _ ((attach_meas k) ha)

theorem mark_constant (μ : Measure Plane) :
    ∀ᵐ z ∂μ.map (attach k), z.2.2 = 1/(k:ℝ) := by
  apply (ae_map_iff (attach_meas k).aemeasurable
    (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)).mpr
  exact Eventually.of_forall fun _ => rfl

/-- This is an identity of ordinary scalar reads. The same formula applies to
each entry of any family of measurable test functions on this sample. -/
theorem scalar_read (μ : Measure Plane) {f : Point → ℝ} (hf : Measurable f) :
    (∫ z, f z * z.2.2 ∂μ.map (attach k)) =
      (∫ p, f (attach k p) ∂μ) * (1/(k:ℝ)) := by
  rw [integral_map (f:=fun z : Point => f z * z.2.2) (attach_meas k).aemeasurable
    (hf.mul (measurable_snd.comp measurable_snd)).aestronglyMeasurable,
    ← integral_mul_const]
  rfl

theorem scalar_positive (μ : Measure Plane) {f : Point → ℝ} (hf : Measurable f) :
    (∫ z, f z * max z.2.2 0 ∂μ.map (attach k)) =
      (∫ p, f (attach k p) ∂μ) * (1/(k:ℝ)) := by
  rw [← scalar_read μ hf]
  apply integral_congr_ae
  filter_upwards [mark_constant (k:=k) μ] with z hz
  rw [hz,max_eq_left (by positivity)]

def scalar (g : Test) (ω : Ω) : ℝ :=
  ((∫ p, g (p.1.toNNReal,p.2) ∂D.N ω) - ∫ p, g (p.1.toNNReal,p.2) ∂planarRate k) *
    (1/(k:ℝ))

theorem scalar_eq {g : Test} (hg : Measurable g) (ω : Ω) :
    D.scalar g ω = finiteNoise D.points (rate k) (fun _ z => max z.2.2 0) g ω ∧
    D.scalar g ω = (∫ z, g (z.1,z.2.1) * z.2.2 ∂D.points ω) -
      ∫ z, g (z.1,z.2.1) * z.2.2 ∂rate k := by
  have hm : Measurable (fun z : Point => g (z.1,z.2.1)) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold scalar finiteNoise finiteRead points
  rw [rate_eq, scalar_positive _ hm, scalar_positive _ hm,scalar_read _ hm,scalar_read _ hm,
    sub_mul]
  exact ⟨rfl,rfl⟩

def box (i : QBox) : Set Plane :=
  Ioc (i.1.1:ℝ) (i.1.2:ℝ) ×ˢ Ioc (i.2.1:ℝ) (i.2.2:ℝ)

theorem box_measurable (i : QBox) : MeasurableSet (box i) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem box_finite (i : QBox) : planeArea (box i) ≠ ∞ := by
  rw [planeArea,box,Measure.prod_prod]
  apply ENNReal.mul_ne_top
  · exact ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (Measure.restrict_le_self _)
  · simp [Real.volume_Ioc]

def win (i : QBox) : Win := ⟨box i,box_measurable i,box_finite i⟩

theorem area_box (i : QBox) (hi : 0 ≤ i.1.1) :
    (planeArea (box i)).toReal =
      max ((i.1.2:ℝ)-i.1.1) 0 * max ((i.2.2:ℝ)-i.2.1) 0 := by
  have ht : Ioc (i.1.1:ℝ) (i.1.2:ℝ) ⊆ Ioi 0 :=
    fun _ h => lt_of_le_of_lt (show (0:ℝ) ≤ i.1.1 by exact_mod_cast hi) h.1
  rw [planeArea,box,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr ht,Real.volume_Ioc,Real.volume_Ioc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']

theorem rational_meas (i : Sheet .all) : Measurable (rationalTest i) :=
  measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ioc)

theorem rational_point (i : Sheet .all) (p : Plane) :
    rationalTest i (p.1.toNNReal,p.2) = (box i.1).indicator (fun _ => (1:ℝ)) p := by
  have ht : (i.1.1.1:ℝ) ≤ i.1.1.2 := by exact_mod_cast i.2.2.1.le
  have hs : 0 ≤ (i.1.1.1:ℝ) := by exact_mod_cast i.2.1
  have he : (p.1.toNNReal ∈ Ioc (startQ i.1) (stopQ i.1)) ↔
      p.1 ∈ Ioc (i.1.1.1:ℝ) (i.1.1.2:ℝ) := by
    rw [mem_Ioc,mem_Ioc,← NNReal.coe_lt_coe,← NNReal.coe_le_coe,startQ,stopQ,
      Real.coe_toNNReal _ hs,Real.coe_toNNReal _ (hs.trans ht),Real.coe_toNNReal']
    simp [lt_max_iff,max_le_iff,not_lt_of_ge hs,hs.trans ht]
  simp only [rationalTest,box,indicator,mem_prod,he]

theorem rational_integral (μ : Measure Plane) (i : Sheet .all) :
    (∫ p, rationalTest i (p.1.toNNReal,p.2) ∂μ) = (μ (box i.1)).toReal := by
  simp_rw [rational_point]
  rw [integral_indicator (box_measurable _),setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem compensator (S : Set Plane) :
    (planarRate k S).toReal = (countRate k S : ℝ) := by
  rw [planarRate,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [countRate,ENNReal.toReal]

/-- The pointwise array uses the actual random measure, including on exceptional
outcomes. This avoids choosing unrelated versions for its countably many entries. -/
def sheet (ω : Ω) : Sheets := fun i => D.scalar (rationalTest i) ω

def array (ω : Ω) : ArrayR := packWhite (D.sheet ω)

theorem sheet_box (ω : Ω) (i : Sheet .all) :
    D.sheet ω i = ((D.N ω (box i.1)).toReal - countRate k (box i.1)) / k := by
  rw [sheet,scalar,rational_integral,rational_integral,compensator,one_div,div_eq_mul_inv]

theorem sheet_meas : Measurable D.sheet := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [sheet_box]
  exact (((D.eval _ (box_measurable _)).ennreal_toReal).sub measurable_const).div_const _

theorem array_meas : Measurable D.array :=
  packWhite_cont.measurable.comp D.sheet_meas

theorem unpack_array (ω : Ω) : unpack (D.array ω) = (D.sheet ω,0) :=
  unpack_pack _

theorem slot_sheet (ω : Ω) (i : Sheet .all) :
    D.array ω (slot (.inl i)) = D.sheet ω i :=
  pack_slot (D.sheet ω,0) (.inl i)

/-- A single probability-one event for *every* rational rectangle. -/
theorem simultaneous :
    ∀ᵐ ω ∂P, ∀ i : Sheet .all, D.array ω (slot (.inl i)) =
      ((D.count (box i.1) ω:ℝ) - countRate k (box i.1)) / k := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [D.version (win i.1)] with ω h
  change D.N ω (box i.1) = (D.count (box i.1) ω:ℝ≥0∞) at h
  rw [slot_sheet,sheet_box,h,ENNReal.toReal_natCast]

theorem physical (ω : Ω) :
    D.sheet ω = (fun i => finiteNoise D.points (rate k)
      (fun _ z => max z.2.2 0) (rationalTest i) ω) ∧
    D.sheet ω = (fun i => (∫ z, rationalTest i (z.1,z.2.1) * z.2.2 ∂D.points ω) -
      ∫ z, rationalTest i (z.1,z.2.1) * z.2.2 ∂rate k) :=
  ⟨funext fun i => (D.scalar_eq (rational_meas i) ω).1,
   funext fun i => (D.scalar_eq (rational_meas i) ω).2⟩

theorem grid_read (ω : Ω) (n : ℕ) (p : Node) (hp : 2 ≤ p.1) :
    D.array ω (gridIndex n p) = Limit.trace D.points (rate k) n p ω := by
  rw [array,packWhite,grid_eval _ n p hp]
  change D.sheet ω (tileSheet n p hp) = _
  simp only [(D.physical ω).1,rationalTest_tile,Limit.trace]

theorem recorded : Recorded P gridIndex D.array D.points (rate k) :=
  fun n p hp => Eventually.of_forall fun ω => (D.grid_read ω n p hp).symm

theorem projected (ω : Ω) :
    tileProjection (unpack (D.array ω)) =
      coordinates (Limit.trace D.points (rate k)) ω := by
  rw [unpack_array]
  funext j
  simp only [tileProjection,coordinates]
  cases Encodable.decode (α := ℕ × Node) j with
  | none => rfl
  | some z =>
    rcases z with ⟨n,p⟩
    by_cases hp : 2 ≤ p.1
    · simp only [hp,ite_true,dite_true]
      simp only [(D.physical ω).1,rationalTest_tile,Limit.trace]
    · simp [hp]

theorem grid_sum (ω : Ω) (N K n : ℕ) (w : Plane → ℝ) :
    productSum gridIndex N K n w (D.array ω) =
      ∑ p ∈ grid N K n, coeff n p w * Limit.trace D.points (rate k) n p ω := by
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [D.grid_read ω n p (fits hp).1]

/-- The elementary multiplier in the Gaussian Hilbert construction is
literally the same centered count at every rational cell. -/
theorem basis_cell [IsProbabilityMeasure P] [F.IsComplete P] {T : ℕ} :
    ∀ᵐ ω ∂P, ∀ (c : BCell F T) (i : Sheet .all), c.S = box i.1 →
      c.output D.toPlane ω = D.array ω (slot (.inl i)) • c.β ω := by
  filter_upwards [D.simultaneous] with ω h
  intro c i he
  rw [BCell.output,he,h i]
  rfl

/-- Raw has no points at zero or at negative times. This is a consequence
of the given law, even though its underlying plane uses real time. -/
theorem positive_time [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, 0 < p.1 := by
  let S : Set Plane := Iic (0:ℝ) ×ˢ univ
  have hz : planeArea S = 0 := by
    rw [planeArea,show S = Iic (0:ℝ) ×ˢ univ from rfl,Measure.prod_prod,
      Measure.restrict_apply measurableSet_Iic,Set.Iic_inter_Ioi,Set.Ioc_self,
      measure_empty,zero_mul]
  let A : Win := ⟨S,measurableSet_Iic.prod MeasurableSet.univ,hz ▸ ENNReal.zero_ne_top⟩
  have hv : ∀ᵐ ω ∂P, D.count A.val ω = 0 := by
    apply (mem_ae_iff_prob_eq_one ((D.measurable A) (measurableSet_singleton 0))).mpr
    have h := Measure.map_apply (μ := P) (D.measurable A) (measurableSet_singleton 0)
    rw [D.law,poissonMeasure_singleton] at h
    have hr : countRate k A.val = 0 := by simp [A,countRate,hz]
    rw [hr] at h
    simpa using h.symm
  filter_upwards [hv,D.version A] with ω h hv'
  rw [ae_iff]
  have he : {p : Plane | ¬ 0 < p.1} = A.val := by ext p; simp [A,S]
  rw [he,hv',h,Nat.cast_zero]

abbrev Earlier (s : ℝ≥0) := {A : Win // ∀ p ∈ A.val, p.1 ≤ s}
abbrev Before (s : ℝ≥0) := {i : Sheet .all // (i.1.1.2:ℝ) ≤ s}
abbrev PointBefore (s : ℝ≥0) := {A : Set Point // MeasurableSet A ∧ ∀ z ∈ A, z.1 ≤ s}

/-- The three fields all include the same ambient null events. -/
@[instance_reducible] def countPast (s : ℝ≥0) : MeasurableSpace Ω :=
  (⨆ A : Earlier s, MeasurableSpace.comap (D.count A.val.val) inferInstance) ⊔ nulls P

@[instance_reducible] def arrayPast (s : ℝ≥0) : MeasurableSpace Ω :=
  (⨆ i : Before s, MeasurableSpace.comap (fun ω => D.array ω (slot (.inl i.1)))
    inferInstance) ⊔ nulls P

@[instance_reducible] def pointPast (s : ℝ≥0) : MeasurableSpace Ω :=
  (⨆ A : PointBefore s, MeasurableSpace.comap (fun ω => D.points ω A.val)
    inferInstance) ⊔ nulls P

theorem countPast_meas {s : ℝ≥0} (A : Win) (h : ∀ p ∈ A.val, p.1 ≤ s) :
    Measurable[D.countPast s] (D.count A.val) :=
  Measurable.of_comap_le (le_sup_of_le_left (le_iSup
    (fun B : Earlier s => MeasurableSpace.comap (D.count B.val.val) inferInstance) ⟨A,h⟩))

theorem countPast_mono : Monotone D.countPast := by
  intro s t h
  exact sup_le (iSup_le fun A => (D.countPast_meas A.1
    (fun p hp => (A.2 p hp).trans (NNReal.coe_le_coe.mpr h))).comap_le) le_sup_right

theorem arrayPast_le (s : ℝ≥0) : D.arrayPast s ≤ D.countPast s := by
  refine sup_le (iSup_le fun i => measurable_iff_comap_le.mp ?_) le_sup_right
  have hm := D.countPast_meas (s:=s) (win i.1.1)
    (fun p hp => le_trans (show p.1 ≤ (i.1.1.1.2:ℝ) from hp.1.2) i.2)
  have hc := (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hm
  exact meas_congr (P:=P) le_sup_right
    ((hc.sub (measurable_const (a:=(countRate k (box i.1.1):ℝ)))).div_const (k:ℝ))
    (D.simultaneous.mono fun _ h => (h i.1).symm)

theorem measured_box (hk : 0 < k) {s : ℝ≥0} (i : QBox)
    (hi : 0 ≤ i.1.1) (ht : (i.1.2:ℝ) ≤ s) :
    Measurable[D.arrayPast s] (fun ω => D.N ω (box i)) := by
  by_cases hb : (box i).Nonempty
  · obtain ⟨p,hp⟩ := hb
    have h1 : (i.1.1:ℝ) < i.1.2 := lt_of_lt_of_le hp.1.1 hp.1.2
    have h2 : (i.2.1:ℝ) < i.2.2 := lt_of_lt_of_le hp.2.1 hp.2.2
    let j : Sheet .all := ⟨i,hi,by exact_mod_cast h1,by exact_mod_cast h2,subset_univ _⟩
    have hslot : Measurable[D.arrayPast s] (fun ω => D.array ω (slot (.inl j))) :=
      Measurable.of_comap_le (le_sup_of_le_left (le_iSup
        (fun l : Before s => MeasurableSpace.comap (fun ω => D.array ω (slot (.inl l.1)))
          inferInstance) ⟨j,ht⟩))
    apply meas_congr (P:=P) le_sup_right (((hslot.mul (measurable_const (a:=(k:ℝ)))).add
      (measurable_const (a:=(countRate k (box i):ℝ)))).ennreal_ofReal)
    filter_upwards [D.simultaneous,D.version (win i)] with ω hw hv
    change D.N ω (box i) = (D.count (box i) ω:ℝ≥0∞) at hv
    change ENNReal.ofReal (D.array ω (slot (.inl j)) * (k:ℝ) +
      (countRate k (box i):ℝ)) = D.N ω (box i)
    rw [hw j,hv,div_mul_cancel₀ _ (by positivity)]
    simp [j]
  · rw [not_nonempty_iff_eq_empty.mp hb]
    simp

private def cuts := ⋃ q : ℚ, {Iic (q : ℝ)}
private def orthants := image2 (· ×ˢ ·) cuts cuts

private lemma orthants_pi : IsPiSystem orthants :=
  Real.isPiSystem_Iic_rat.prod Real.isPiSystem_Iic_rat

private lemma orthants_gen : (inferInstance : MeasurableSpace Plane) = generateFrom orthants := by
  have span : IsCountablySpanning cuts := by
    refine ⟨fun n => Iic ((n:ℚ):ℝ),fun n => mem_iUnion.mpr ⟨n,rfl⟩,
      eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n,by simpa using hn.le⟩
  have hc : generateFrom cuts = (inferInstance : MeasurableSpace ℝ) :=
    (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat).symm
  exact (generateFrom_eq_prod hc hc span span).symm

private def partBox (r : ℚ) (n : ℕ) : QBox := ((0,r),(-(n:ℚ),n))

private theorem local_past (hk : 0 < k) (r : ℚ) (n : ℕ)
    (A : Set Plane) (ha : MeasurableSet A) :
    Measurable[D.arrayPast (r:ℝ).toNNReal]
      (fun ω => ((D.N ω).restrict (box (partBox r n))) A) := by
  have ht : (r:ℝ) ≤ (r:ℝ).toNNReal := Real.le_coe_toNNReal _
  induction A,ha using MeasurableSpace.induction_on_inter orthants_gen orthants_pi with
  | empty => simp
  | basic S hS =>
    obtain ⟨T,hT,U,hU,rfl⟩ := hS
    obtain ⟨t,ht'⟩ := mem_iUnion.mp hT
    obtain ⟨x,hx⟩ := mem_iUnion.mp hU
    rw [mem_singleton_iff.mp ht',mem_singleton_iff.mp hx]
    let i : QBox := ((0,min r t),(-(n:ℚ),min (n:ℚ) x))
    have he : (Iic (t:ℝ) ×ˢ Iic (x:ℝ)) ∩ box (partBox r n) = box i := by
      ext p
      simp only [box,partBox,i,mem_inter_iff,mem_prod,mem_Iic,mem_Ioc,
        Rat.cast_min,le_min_iff]
      tauto
    simp only [Measure.restrict_apply (measurableSet_Iic.prod measurableSet_Iic),he]
    exact D.measured_box hk i le_rfl ((show (i.1.2:ℝ) ≤ r from by
      simp [i]).trans ht)
  | compl S hS ih =>
    have hwin := D.measured_box hk (partBox r n) le_rfl ht
    apply meas_congr (P:=P) le_sup_right (hwin.sub ih)
    filter_upwards [D.version (win (partBox r n))] with ω hω
    have hf : IsFiniteMeasure ((D.N ω).restrict (box (partBox r n))) := by
      constructor
      rw [Measure.restrict_apply .univ,univ_inter]
      exact lt_of_eq_of_lt hω (ENNReal.natCast_lt_top _)
    rw [measure_compl hS (measure_ne_top _ _),Measure.restrict_apply .univ,univ_inter]
    rfl
  | iUnion s hd hm ih =>
    have he (ω) := measure_iUnion (μ := (D.N ω).restrict (box (partBox r n))) hd hm
    simp_rw [he]
    let := D.arrayPast (r:ℝ).toNNReal
    exact Measurable.tsum ih

theorem eval_past [IsProbabilityMeasure P] (hk : 0 < k) (r : ℚ) (hr : 0 ≤ r)
    {A : Set Plane} (ha : MeasurableSet A) (hs : ∀ p ∈ A, p.1 ≤ (r:ℝ).toNNReal) :
    Measurable[D.arrayPast (r:ℝ).toNNReal] (fun ω => D.N ω A) := by
  have hh : Measurable[D.arrayPast (r:ℝ).toNNReal]
      (fun ω => ⨆ n, D.N ω (A ∩ box (partBox r n))) := by
    have h := fun n => D.local_past hk r n A ha
    simp only [Measure.restrict_apply ha] at h
    let := D.arrayPast (r:ℝ).toNNReal
    exact Measurable.iSup h
  apply meas_congr (P:=P) le_sup_right hh
  filter_upwards [D.positive_time] with ω hω
  have mon : Monotone (fun n => A ∩ box (partBox r n)) := by
    intro i j hij p hp
    have h : (i:ℝ) ≤ j := by exact_mod_cast hij
    simp only [box,partBox,mem_inter_iff,mem_prod,mem_Ioc,Rat.cast_neg,Rat.cast_natCast] at hp ⊢
    exact ⟨hp.1,hp.2.1,lt_of_le_of_lt (neg_le_neg h) hp.2.2.1,hp.2.2.2.trans h⟩
  rw [← mon.measure_iUnion,← inter_iUnion]
  apply measure_congr
  filter_upwards [hω] with p hp
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  have ht := hs p h
  rw [Real.coe_toNNReal _ (by exact_mod_cast hr)] at ht
  obtain ⟨n,hn⟩ := exists_nat_gt |p.2|
  obtain ⟨hl,hu⟩ := abs_lt.mp hn
  apply mem_iUnion.mpr
  exact ⟨n,by simpa [box,partBox] using And.intro (And.intro hp ht) (And.intro hl hu.le)⟩

/-- Recovery of every finite-window count, including versions defined separately
on null sets. Unbounded measurable evaluations were covered by eval_past. -/
theorem countPast_eq [IsProbabilityMeasure P] (hk : 0 < k) (r : ℚ) (hr : 0 ≤ r) :
    D.countPast (r:ℝ).toNNReal = D.arrayPast (r:ℝ).toNNReal := by
  refine le_antisymm (sup_le (iSup_le fun A => measurable_iff_comap_le.mp ?_) le_sup_right)
    (D.arrayPast_le _)
  have he : (fun ω => D.N ω A.1.1) =ᵐ[P]
      (fun n : ℕ => (n:ℝ≥0∞)) ∘ D.count A.1.1 := D.version A.1
  have hm := meas_congr (P:=P) le_sup_right (D.eval_past hk r hr A.1.2.1 A.2) he
  let := D.arrayPast (r:ℝ).toNNReal
  exact ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).measurableEmbedding
    Nat.cast_injective).measurable_comp_iff.mp hm

/-- The point process here is exactly the deterministic marking of the plane
process. Its full past uses every Borel subset of the marked point space. -/
theorem pointPast_eq [IsProbabilityMeasure P] (hk : 0 < k) (r : ℚ) (hr : 0 ≤ r) :
    D.pointPast (r:ℝ).toNNReal = D.arrayPast (r:ℝ).toNNReal := by
  refine le_antisymm (sup_le (iSup_le fun A => measurable_iff_comap_le.mp ?_) le_sup_right) ?_
  · simp only [points,Measure.map_apply (attach_meas k) A.2.1]
    refine D.eval_past hk r hr ((attach_meas k) A.2.1) ?_
    intro p hp
    exact (Real.le_coe_toNNReal p.1).trans (NNReal.coe_le_coe.mpr (A.2.2 (attach k p) hp))
  · rw [← D.countPast_eq hk r hr]
    refine sup_le (iSup_le fun A => measurable_iff_comap_le.mp ?_) le_sup_right
    let B : Set Point := forgetMark ⁻¹' A.1.1
    have mb : MeasurableSet B := forgetMark_meas A.1.2.1
    have hb : ∀ z ∈ B, z.1 ≤ (r:ℝ).toNNReal :=
      fun z hz => NNReal.coe_le_coe.mp (A.2 (forgetMark z) hz)
    have hm : Measurable[D.pointPast (r:ℝ).toNNReal] (fun ω => D.points ω B) :=
      Measurable.of_comap_le (le_sup_of_le_left (le_iSup
        (fun C : PointBefore (r:ℝ).toNNReal =>
          MeasurableSpace.comap (fun ω => D.points ω C.val) inferInstance) ⟨B,mb,hb⟩))
    have he : (fun ω => D.points ω B) =ᵐ[P]
        (fun n : ℕ => (n:ℝ≥0∞)) ∘ D.count A.1.1 := by
      filter_upwards [D.positive_time,D.version A.1] with ω hp hv
      rw [points,Measure.map_apply (attach_meas k) mb]
      refine Eq.trans (measure_congr ?_) hv
      filter_upwards [hp] with p h
      change forgetMark (attach k p) ∈ A.1.1 ↔ p ∈ A.1.1
      rw [show forgetMark (attach k p) = p by
        exact Prod.ext (Real.coe_toNNReal _ h.le) rfl]
    have hh := meas_congr (P:=P) le_sup_right hm he
    let := D.pointPast (r:ℝ).toNNReal
    exact ((measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).measurableEmbedding
      Nat.cast_injective).measurable_comp_iff.mp hh

section Usual
variable [F.IsComplete P]

theorem countPast_le (s : ℝ≥0) : D.countPast s ≤ F s :=
  sup_le (iSup_le fun A => (D.past s A.1 A.2).comap_le)
    (generateFrom_le fun _ h =>
      Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P) h s)

def completed : Filtration ℝ≥0 m where
  seq := D.countPast
  mono' := D.countPast_mono
  le' := fun s => (D.countPast_le s).trans (F.le s)

/-- The usual augmentation is formed from the past of this driver alone. -/
def natural : Filtration ℝ≥0 m := D.completed.rightCont

instance natural_complete : D.natural.IsComplete P := by
  constructor
  intro S hs s
  exact D.completed.le_rightCont s S
    (show MeasurableSet[D.countPast s] S from null_meas (P:=P) le_sup_right hs)

instance natural_rc : D.natural.IsRightContinuous := by
  unfold natural
  infer_instance

theorem natural_rational (s : ℝ≥0) :
    D.natural s = ⨅ r : ℚ, ⨅ _ : (s:ℝ) < r, D.countPast (r:ℝ).toNNReal := by
  rw [natural,Filtration.rightCont_eq]
  refine le_antisymm (le_iInf fun r => le_iInf fun hr => ?_)
    (le_iInf fun t => le_iInf fun ht => ?_)
  · exact iInf₂_le_of_le (r:ℝ).toNNReal (NNReal.coe_lt_coe.mp
      (lt_of_lt_of_le hr (Real.le_coe_toNNReal _))) le_rfl
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr ht)
    refine iInf₂_le_of_le q hq (D.countPast_mono ?_)
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (s.2.trans hq.le)]
    exact hq'.le

theorem natural_eq [IsProbabilityMeasure P] (hk : 0 < k) (s : ℝ≥0) :
    D.natural s = (⨅ r : ℚ, ⨅ _ : (s:ℝ) < r, D.arrayPast (r:ℝ).toNNReal) ∧
    D.natural s = (⨅ r : ℚ, ⨅ _ : (s:ℝ) < r, D.pointPast (r:ℝ).toNNReal) := by
  rw [D.natural_rational]
  constructor
  · exact iInf_congr fun r => iInf_congr fun hr =>
      D.countPast_eq hk r (by exact_mod_cast (s.2.trans hr.le))
  · refine iInf_congr fun r => iInf_congr fun hr => ?_
    have h : 0 ≤ r := by exact_mod_cast (s.2.trans hr.le)
    exact (D.countPast_eq hk r h).trans (D.pointPast_eq hk r h).symm

theorem array_adapted (s : ℝ≥0) (i : Sheet .all) (hi : (i.1.1.2:ℝ) ≤ s) :
    Measurable[D.natural s] (fun ω => D.array ω (slot (.inl i))) := by
  apply Measurable.of_comap_le
  apply le_trans _ (D.completed.le_rightCont s)
  apply le_trans _ (D.arrayPast_le s)
  exact le_sup_of_le_left (le_iSup
    (fun j : Before s => MeasurableSpace.comap (fun ω => D.array ω (slot (.inl j.1)))
      inferInstance) ⟨i,hi⟩)

variable [F.IsRightContinuous]

theorem natural_le : D.natural ≤ F := by
  intro s
  refine le_trans ?_ (Filtration.IsRightContinuous.RC (𝓕:=F) s)
  rw [natural,Filtration.rightCont_eq,Filtration.rightCont_eq]
  exact iInf_mono fun t => iInf_mono fun _ => D.countPast_le t

/-- Shrink the given driver to its own usual filtration. This statement does
not claim arbitrary fields predictable for a larger filtration are predictable
for the smaller one. -/
def onNatural : Raw P D.natural k where
  N := D.N
  eval := D.eval
  count := D.count
  measurable := D.measurable
  version := D.version
  law := D.law
  disjoint := D.disjoint
  past s A h := (D.countPast_meas A h).mono (D.completed.le_rightCont s) le_rfl
  future s := indep_of_indep_of_le (D.future s) (D.natural_le s) le_rfl

theorem same_driver [IsProbabilityMeasure P] :
    D.onNatural.toPlane.N = D.N ∧ D.onNatural.toPlane.count = D.count ∧
      D.onNatural.array = D.array ∧ D.onNatural.points = D.points :=
  ⟨rfl,rfl,rfl,rfl⟩

end Usual

/-- Exactly the restriction by includeSheet used in the Gaussian side
projections. For the future, independence is for the entire countable vector. -/
def side (c : Side) (ω : Ω) : Sheet c → ℝ :=
  fun i => D.sheet ω (includeSheet i)

private lemma box_time {c : Side} (i : Sheet c) (p : Plane) (hp : p ∈ box i.1) :
    p.1.toNNReal ∈ times c ∧ (p.1.toNNReal:ℝ) = p.1 := by
  have ha : 0 ≤ (i.1.1.1:ℝ) := by exact_mod_cast i.2.1
  have hp' : 0 < p.1 := ha.trans_lt hp.1.1
  have hb : 0 ≤ (i.1.1.2:ℝ) := hp'.le.trans hp.1.2
  refine ⟨i.2.2.2.2 ?_,Real.coe_toNNReal _ hp'.le⟩
  rw [mem_Ioc,← NNReal.coe_lt_coe,← NNReal.coe_le_coe,startQ,stopQ,
    Real.coe_toNNReal _ ha,Real.coe_toNNReal _ hb,Real.coe_toNNReal _ hp'.le]
  exact hp.1

private def countsSide (c : Side) (ω : Ω) : Sheet c → ℝ :=
  fun i => ((D.count (box i.1) ω:ℝ) - countRate k (box i.1)) / k

private theorem same_side (c : Side) : D.countsSide c =ᵐ[P] D.side c := by
  filter_upwards [D.simultaneous] with ω hw
  funext i
  exact (hw (includeSheet i)).symm.trans (D.slot_sheet ω (includeSheet i))

theorem side_past [F.IsComplete P] (r : ℚ) :
    Measurable[F (r:ℝ).toNNReal] (D.side (.past r)) := by
  have hh : Measurable[F (r:ℝ).toNNReal] (D.countsSide (.past r)) := by
    apply @Measurable.of_eval Ω (Sheet (.past r)) (fun _ => ℝ) (F (r:ℝ).toNNReal) _
    intro i
    have hs : ∀ p ∈ (win i.1).val, p.1 ≤ ((r:ℝ).toNNReal:ℝ) := by
      intro p hp
      obtain ⟨ht,he⟩ := box_time i p hp
      exact he.ge.trans (le_trans (show (p.1.toNNReal:ℝ) ≤ r from ht)
        (Real.le_coe_toNNReal _))
    have hm := D.past (r:ℝ).toNNReal (win i.1) hs
    exact ((((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hm).sub
      measurable_const).div_const _)
  exact meas_congr (P:=P) (generateFrom_le fun _ h =>
    Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P) h _) hh (D.same_side _)

theorem side_future {E : Type*} [MeasurableSpace E] (r : ℚ) (hr : 0 ≤ r)
    {X : Ω → E} (hx : Measurable[F (r:ℝ).toNNReal] X) :
    IndepFun X (D.side (.future r)) P := by
  have hh : Measurable[observations D.count (r:ℝ).toNNReal] (D.countsSide (.future r)) := by
    apply @Measurable.of_eval Ω (Sheet (.future r)) (fun _ => ℝ)
      (observations D.count (r:ℝ).toNNReal) _
    intro i
    have hs : ∀ p ∈ (win i.1).val, ((r:ℝ).toNNReal:ℝ) < p.1 := by
      intro p hp
      obtain ⟨ht,he⟩ := box_time i p hp
      rw [Real.coe_toNNReal _ (by exact_mod_cast hr),← he]
      exact ht
    have hm : Measurable[observations D.count (r:ℝ).toNNReal] (D.count (box i.1)) :=
      Measurable.of_comap_le (le_iSup (fun A : Later (r:ℝ).toNNReal =>
        MeasurableSpace.comap (D.count A.val.val) inferInstance) ⟨win i.1,hs⟩)
    exact ((((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hm).sub
      measurable_const).div_const _)
  have hi : IndepFun X (D.countsSide (.future r)) P :=
    indep_of_indep_of_le (D.future _) hx.comap_le hh.comap_le
  exact hi.congr EventuallyEq.rfl (D.same_side _)

theorem cut_indep [F.IsComplete P] {E : Type*} [MeasurableSpace E] (r : ℚ) (hr : 0 ≤ r)
    {X : Ω → E} (hx : Measurable[F (r:ℝ).toNNReal] X) :
    IndepFun (fun ω => (X ω,D.side (.past r) ω)) (D.side (.future r)) P :=
  D.side_future r hr (hx.prodMk (D.side_past r))

/-- Finite scalar test expansions, including overlapping rectangles and
arbitrary real coefficients. There is no disjointness assumption on the tests. -/
private theorem basis_integral (μ : Measure Plane)
    (hf : ∀ i : Sheet .all, μ (box i.1) ≠ ∞)
    {ι : Type*} (s : Finset ι) (i : ι → Sheet .all) (a : ι → ℝ) :
    (∫ p, ∑ j ∈ s, a j * rationalTest (i j) (p.1.toNNReal,p.2) ∂μ) =
      ∑ j ∈ s, a j * (μ (box (i j).1)).toReal := by
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,rational_integral]
  · intro j _
    apply Integrable.const_mul
    simp_rw [rational_point]
    exact (integrable_indicator_iff (box_measurable _)).mpr (integrableOn_const (hf (i j)))

theorem scalar_expansion {ι : Type*} :
    ∀ᵐ ω ∂P, ∀ (s : Finset ι) (i : ι → Sheet .all) (a : ι → ℝ),
      D.scalar (fun z => ∑ j ∈ s, a j * rationalTest (i j) z) ω =
        ∑ j ∈ s, a j * D.array ω (slot (.inl (i j))) := by
  filter_upwards [ae_all_iff.mpr (fun i : Sheet .all => D.version (win i.1))] with ω h
  intro s i a
  have hN : ∀ i : Sheet .all, D.N ω (box i.1) ≠ ∞ :=
    fun j => (h j).trans_ne (ENNReal.natCast_ne_top _)
  have hν : ∀ i : Sheet .all, planarRate k (box i.1) ≠ ∞ := by
    intro j
    rw [planarRate,smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (box_finite _)
  rw [scalar,basis_integral _ hN,basis_integral _ hν,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slot_sheet,sheet_box,compensator,← mul_sub,one_div,div_eq_mul_inv,mul_assoc]

section Legacy
variable [IsProbabilityMeasure P] {δ : Stable.Index} (M : MarkedPRM δ P F) (hk : 0 < k)

/-- Optional comparison when the input actually was obtained by selecting
an atomic layer. The direct record above requires no such representation. -/
theorem selected_points :
    (ofMarked M hk).points = Driven.observed M (atomic δ hk) := by
  funext ω
  change (((Driven.observed M (atomic δ hk) ω).map forgetMark).map (attach k)) = _
  rw [Measure.map_map (attach_meas k) forgetMark_meas,Driven.observed,Limit.select,
    Measure.map_map ((attach_meas k).comp forgetMark_meas) (relabel_meas _)]
  apply congrArg (fun f => Measure.map f ((M.N ω).restrict (markSet (atomic δ hk))))
  funext p
  rcases p with ⟨t,x,z⟩
  simp [attach,forgetMark,relabel,atomic,Prod.map]

theorem selected_sheet :
    (ofMarked M hk).sheet = finiteSheet M (atomic δ hk) := by
  funext ω
  rw [((ofMarked M hk).physical ω).1,selected_points]
  unfold finiteSheet
  rw [atomic_intensity]
  rfl

theorem selected_grid (ω : Ω) :
    tileProjection (unpack ((ofMarked M hk).array ω)) = Limit.raw M (atomic δ hk) ω := by
  rw [unpack_array,selected_sheet]
  exact finite_projection M (atomic δ hk) (fun _ => 0) ω

end Legacy

#check rate_eq
#check scalar_eq
#check scalar_expansion
#check simultaneous
#check basis_cell
#check array_meas
#check recorded
#check projected
#check grid_sum
#check physical
#check countPast_eq
#check pointPast_eq
#check natural_eq
#check same_driver
#check cut_indep
#print axioms rate_eq
#print axioms scalar_eq
#print axioms scalar_expansion
#print axioms simultaneous
#print axioms basis_cell
#print axioms array_meas
#print axioms recorded
#print axioms projected
#print axioms grid_sum
#print axioms physical
#print axioms countPast_eq
#print axioms pointPast_eq
#print axioms natural_eq
#print axioms natural_complete
#print axioms natural_rc
#print axioms onNatural
#print axioms same_driver
#print axioms cut_indep
#check selected_points
#check selected_sheet
#check selected_grid
#print axioms selected_points
#print axioms selected_sheet
#print axioms selected_grid

end SHEUnified.K2.FilteredPlane.Raw
