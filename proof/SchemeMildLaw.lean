import SchemeFullLaw
import Actual.FromLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem

/-! A path in the density space for an arbitrary predictable solution of the
finite equation. This proof does not assume that it equals the chosen Picard
version, even at an atom. We use the original predictable values at all atoms. -/

section Single
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : Index} {k : ℕ} {a γ : ℝ} {v : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {b : Scheme a}

/-- At any t ≤ T one may compute the uncompensated shot on the **fixed**
finite tape up to T. The strict upper boundary works also for t = T. -/
theorem shot_tape {ν : Measure Point} (hν : Boxes k ν) {T : ℝ≥0} {t : ℝ}
    (ht : t ≤ T) (w : Point → ℝ) (hw : ∀ z : Point, ¬ |z.2.1| ≤ (k:ℝ) → w z = 0)
    (x : ℝ) : shot (history k ν T : Measure Point) w t x = shot ν w t x := by
  change shot ((clean k ν).restrict (sector k T)) w t x = _
  rw [clean_eq hν,past_shot,past_shot,Measure.restrict_restrict (Driven.earlier_meas _),
    inter_comm (Driven.earlier t),← Measure.restrict_restrict (sector_meas k T) (t:=Driven.earlier t)
      (μ:=ν),← integral_indicator (sector_meas k T)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (Driven.earlier_meas t)] with z hz
  by_cases h : |z.2.1| ≤ k
  · rw [indicator_of_mem (show z ∈ sector k T from
      ⟨hz.1,NNReal.coe_lt_coe.mp (hz.2.trans_le ht),h⟩)]
  simp [hw z h]

theorem finite_valid (D : MarkedPRM α P F) (L : Layer α k)
    (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) (hv : Paths.PredictableField F.predictable v)
    (he : StageMild P μ k (Driven.observed D L) (select L (intensity α)) b γ v) :
    ∀ᵐ ω ∂P, Valid (slices v ω) := by
  filter_upwards [(Limit.boxes D L).1,sparse_history D L,he] with ω hb hs hw
  let p := recipe L b hk hg
  let d := 1/(k:ℝ)
  let U : Profile := fun s x => (v s.toNNReal ω x : ℝ)
  have hm : Measurable (fun z : Plane => v z.1.toNNReal ω z.2) :=
    (SHEClosed.Weighted.field_measurable F hv).comp
      (f:=fun z : Plane => (ω,z)) (measurable_const.prodMk measurable_id)
  have hu : Measurable (Function.uncurry U) := NNReal.continuous_coe.measurable.comp hm
  have heq : strength p U = marked b γ k v ω := by
    funext z
    simp only [strength,U,Real.toNNReal_coe,marked,p,recipe_coeff L b hk hg]
  have hcut (z : Point) (hx : ¬ |z.2.1| ≤ (k:ℝ)) : marked b γ k v ω z = 0 := by
    simp [marked,Conditional.coefficient,hx]
  have hpos (s y : ℝ) : 0 ≤ shot (select L (intensity α)) (marked b γ k v ω) s y := by
    rw [past_shot]
    exact integral_nonneg fun z => mul_nonneg (heatKernel_nonneg _ _)
      (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
  have hl (T : ℝ≥0) {q : ℝ≥0∞} (hq : q = 1 ∨ q = 2) :
      MemLp (value (slices v ω)) q (Clock.spaceTime T) := by
    let M := history k (Driven.observed D L ω) T
    let G := fun z : Plane => forcing p μ d M U z.1 z.2
    have hg' : Measurable G :=
      (forcing_meas p μ d (U := fun _ => U) (hu.comp measurable_snd)).comp
        (f:=fun z : Plane => (M,z)) (measurable_const.prodMk measurable_id)
    have hbound : ∀ᵐ z ∂Clock.spaceTime T, ‖Function.uncurry U z‖ ≤ ‖G z‖ := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hu.norm hg'.norm)).mpr
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hw,
        ae_restrict_mem measurableSet_Ioc] with s hsw ht
      filter_upwards [hsw] with y hy
      change ‖(v s.toNNReal ω y : ℝ)‖ ≤ ‖forcing p μ d M U s y‖
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _),hy,forcing,heq,
        shot_tape (ν := Driven.observed D L ω) hb ht.2 _ hcut,Real.norm_eq_abs]
      exact (sub_le_self _ (hpos s y)).trans (le_abs_self _)
    exact (forcing_lp p μ (d:=d) (by unfold d; positivity) T (hs T) U hq).of_le
      hu.aestronglyMeasurable hbound
  exact ⟨hm,fun n => hl n (Or.inl rfl),fun n => hl n (Or.inr rfl)⟩

theorem finite_inputs (D : MarkedPRM α P F) (L : Layer α k)
    (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) (hv : Paths.PredictableField F.predictable v)
    (he : StageMild P μ k (Driven.observed D L) (select L (intensity α)) b γ v) :
    represents P read (path v) v ∧
    StageEq P μ k (Driven.observed D L) (select L (intensity α)) b γ v :=
  ⟨path_rep (finite_valid D L hk hg hv he),
   stage_eq hk hg.1 hg.2 hv (Limit.boxes D L).1 (Limit.boxes D L).2 he⟩

end Single

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space}

variable {u : ∀ n, Paths.Field (Ωn n)}

/-- No identification of the given predictable fields with the constructed
version is needed. All finite path-space inputs follow from StageMild. -/
theorem gaussian_mild (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (he : ∀ n, StageMild (Pn n) μ (k n) (Driven.observed (B n) (atomic δ (hp n)))
      (select (atomic δ (hp n)) (intensity δ)) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (path (u n) ω,finiteSheet (B n) (atomic δ (hp n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P (fun n => path (u n)) Z
        (fun n => finiteSheet (B n) (atomic δ (hp n))) (whiteSheet W)
        (fun n => pre (B n) (atomic δ (hp n)) b γ (u n)) hw.noise ∧
      Recovered P F 2 μ v hw.noise := by
  let L := fun n => atomic δ (hp n)
  let Y := fun n => packWhite ∘ finiteSheet (B n) (L n)
  have hγ : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  have H (n) := finite_inputs (B n) (L n) (hp n) (white_range hg hg') (hu n) (he n)
  obtain ⟨hw,hi⟩ := realized_white W b hg hg' hv (represented_local coords hz hv)
  have ha := gaussian_approx (idx := gridIndex) (Dn := Y) (A := packWhite ∘ whiteSheet W)
    hp hk b hγ coords (fun n => (H n).1) hu B
    (fun n => finite_record (B n) (L n) (fun _ => 0)) hz hv (white_record_full W) hw
    (encode_law packWhite_cont law)
  exact ⟨hw,decode_law (e := packWhite) (d := Prod.fst ∘ unpack)
      (continuous_fst.comp unpack_cont) sheet_unpack ha,
    recover_limit (B := B) (Dn := Y) (A := packWhite ∘ whiteSheet W) L hk b hγ
      coords (fun n => (H n).1) hu hz hv (fun n => (H n).2) hi ha⟩

/-- The count channel can be that of the retained PRM or the original PRM.
Nothing is requested of C separately from the joint law on the full product. -/
theorem stable_mild (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (he : ∀ n, StageMild (Pn n) μ (k n) (Driven.observed (B n) (truncated α (hp n)))
      (select (truncated α (hp n)) (intensity α)) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (C : ∀ n, Ωn n → Counts)
    (law : TendstoInDistribution
      (fun n ω => (path (u n) ω,(finiteSheet (B n) (truncated α (hp n)) ω,C n ω)))
      atTop (fun ω => (Z ω,Group17.StableArray.fullArray D .all ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      FullLaw Pn P (fun n => path (u n)) Z
        (fun n ω => (finiteSheet (B n) (truncated α (hp n)) ω,C n ω))
        (Group17.StableArray.fullArray D .all)
        (fun n => pre (B n) (truncated α (hp n)) b γ (u n)) H ∧
      Recovered P F α.val μ v H := by
  let L := fun n => truncated α (hp n)
  let Y := fun n (ω : Ωn n) => pack (finiteSheet (B n) (L n) ω,C n ω)
  let A := pack ∘ Group17.StableArray.fullArray D .all
  have hγ : Admissible α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  have hs (n) := finite_inputs (B n) (L n) (hp n) (stable_range α hg hg') (hu n) (he n)
  obtain ⟨I,hi,_⟩ := stable_limit_ramps D b hg hg' hv (represented_local coords hz hv)
  let H := fun t g => I g t
  have hI : Realized P F α.val (amplitude b γ v) H := Or.inr ⟨α,D,rfl,hi⟩
  have ha := stable_approx (idx := gridIndex) (Dn := Y) (A := A) (H := H)
    hp hk b hγ coords (fun n => (hs n).1) hu B
    (fun n => finite_record (B n) (L n) (C n)) hz hv (stable_record_full D)
    (fun g hg0 => ⟨(hi g hg0).1,(hi g hg0).2.1⟩) (encode_law pack_cont law)
  exact ⟨H,hi,decode_law (e := pack) unpack_cont unpack_pack ha,
    recover_limit (B := B) (Dn := Y) (A := A) L hk b hγ
      coords (fun n => (hs n).1) hu hz hv (fun n => (hs n).2) hI ha⟩


/-- Borel multipliers given only on the open time strip of the statement. -/
def QT (N : ℕ) : Set (ℝ × ℝ) := Ioo 0 (N:ℝ) ×ˢ univ
def zeroTest {N : ℕ} (g : QT N → ℝ) : Test :=
  fun z => Function.extend (Subtype.val : QT N → ℝ × ℝ) g (fun _ => 0) ((z.1:ℝ),z.2)

theorem zeroTest_inside {N : ℕ} (g : QT N → ℝ) (z : QT N) :
    zeroTest g (z.val.1.toNNReal,z.val.2) = g z := by
  rw [zeroTest,Real.coe_toNNReal _ z.property.1.1.le]
  exact Subtype.val_injective.extend_apply g _ z

theorem zeroTest_outside {N : ℕ} (g : QT N → ℝ) : Within N (zeroTest g) := by
  intro z hz
  apply Function.extend_apply'
  rintro ⟨w,hw⟩
  have h := w.property
  rw [hw] at h
  exact hz (by simpa only [mem_Ioo,← NNReal.coe_lt_coe,NNReal.coe_zero,NNReal.coe_natCast]
    using h.1)

theorem zeroTest_good {N : ℕ} {g : QT N → ℝ} (hm : Measurable g)
    (hb : Bornology.IsBounded (Set.range g)) : Good (zeroTest g) := by
  have hQ : MeasurableSet (QT N) := measurableSet_Ioo.prod MeasurableSet.univ
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  refine ⟨((MeasurableEmbedding.subtypeVal hQ).measurable_extend hm
    (measurable_const (a:=(0:ℝ)))).comp
    ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd),
    max C 0,fun z => ?_⟩
  by_cases ht : z.1 ∈ Ioo 0 (N:ℝ≥0)
  · have he : ((z.1:ℝ),z.2) ∈ QT N := by
      exact ⟨by simpa only [mem_Ioo,← NNReal.coe_lt_coe,NNReal.coe_zero,NNReal.coe_natCast]
        using ht,mem_univ _⟩
    let w : QT N := ⟨_,he⟩
    have h : zeroTest g z = g w := Subtype.val_injective.extend_apply g _ w
    rw [h]
    exact (hC _ (mem_range_self w)).trans (le_max_left _ _)
  rw [zeroTest_outside g z ht,norm_zero]
  exact le_max_right _ _

theorem FullLaw.integral_on_Q {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {Yn : ∀ n, Ωn n → Y} {A : Ω → Y} {Jn : ∀ n, Test → Ωn n → ℝ} {H : ℝ≥0 → Test → Ω → ℝ}
    (law : FullLaw Pn P X Z Yn A Jn H)
    {N : ℕ} (hN : 0 < N) (g : QT N → ℝ) (hm : Measurable g)
    (hb : Bornology.IsBounded (Set.range g)) :
    TendstoInDistribution (fun n ω => ((X n ω,Yn n ω),Jn n (zeroTest g) ω)) atTop
      (fun ω => ((Z ω,A ω),H N (zeroTest g) ω)) Pn P :=
  law N hN _ (zeroTest_good hm hb) (zeroTest_outside g)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
/-- One common output H for smooth tests and the mass identity. -/
theorem averaged_and_mass {a : ℝ} {μ : FiniteMeasure ℝ} {H : ℝ≥0 → Test → Ω → ℝ}
    (hr : Recovered P F a μ v H) :
    Averaged P μ v H ∧
    (∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (v t.toNNReal ω y : ℝ)) = μ.toMeasure.real univ + H t.toNNReal (flat 1) ω) :=
  ⟨hr.1,hr.2.1⟩

omit [F.IsRightContinuous] in
/-- When the driver construction supplies the past inclusion rather than
a chosen representative, no separate path/representative hypothesis is needed. -/
theorem display_full {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {Yn : ∀ n, Ωn n → Y} {A : Ω → Y}
    (hf : ∀ t, seen Z t ≤ F t)
    (law : TendstoInDistribution (fun n ω => (X n ω,Yn n ω)) atTop
      (fun ω => (Z ω,A ω)) Pn P) :
    Paths.PredictableField F.predictable (display Z) ∧
      represents P read Z (display Z) ∧ path (display Z) = Z := by
  have hm : AEMeasurable Z P := law.aemeasurable_limit.fst
  have hz : Measurable Z := meas_ae (P:=P) (F:=F) hm.measurable_mk hm.ae_eq_mk
  have hp : pastFilter hz ≤ F := hf
  have hv := display_pred hp
  have he := path_display hp
  have h := limit_rep (P := P) hv (display_local hp)
  rw [he] at h
  exact ⟨hv,h,he⟩

end SHEClosed.Actual.PathSpace.Group08

#print axioms SHEClosed.Actual.PathSpace.Group08.finite_valid
#print axioms SHEClosed.Actual.PathSpace.Group08.finite_inputs

#print axioms SHEClosed.Actual.PathSpace.Group08.gaussian_mild
#print axioms SHEClosed.Actual.PathSpace.Group08.stable_mild

#print axioms SHEClosed.Actual.PathSpace.Group08.FullLaw.integral_on_Q
#print axioms SHEClosed.Actual.PathSpace.Group08.averaged_and_mass
#print axioms SHEClosed.Actual.PathSpace.Group08.display_full
#print axioms SHEClosed.Actual.PathSpace.Group08.zeroTest_inside
