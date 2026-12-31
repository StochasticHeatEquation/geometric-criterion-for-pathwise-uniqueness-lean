import Unified.DotTakeover.Halfline.HalflineRawWeakPath
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Takeover SHEClosed.Actual.Takeover.Halfline SHEClosed.Actual.Takeover.Unsmoothed
open SHEClosed.Actual.Limit SHEClosed.Actual.Driven SHEClosed.Actual.Slice
open SheTheorem Unified.Stable SHEClosed.Actual.PathSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline.Marginal
attribute [local instance] measure_borel measure_countable

def safe {X : Type*} [MeasurableSpace X] (ν : Measure X) : FiniteMeasure X := by
  classical
  exact if h : IsFiniteMeasure ν then ⟨ν,h⟩ else 0

theorem safe_meas {X : Type*} [MeasurableSpace X] : Measurable (@safe X _) := by
  classical
  have h : MeasurableSet {ν : Measure X | IsFiniteMeasure ν} := by
    have e : {ν : Measure X | IsFiniteMeasure ν} = {ν | ν univ < ∞} :=
      Set.ext fun ν => ⟨fun hv => hv.measure_univ_lt_top, fun hv => ⟨hv⟩⟩
    rw [e]
    exact measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const
  suffices Measurable (fun ν : Measure X => (safe ν : Measure X)) from this.subtype_mk
  have eq : (fun ν : Measure X => (safe ν : Measure X)) =
      fun ν : Measure X => if IsFiniteMeasure ν then ν else 0 := by
    funext ν
    unfold safe
    by_cases hν : IsFiniteMeasure ν
    · erw [dite_eq_left hν,ite_eq_left hν]
      rfl
    · erw [dite_eq_right hν,ite_eq_right hν]
      rfl
  rw [eq]
  exact Measurable.ite h measurable_id measurable_const

theorem rmeas {X : Type*} [MeasurableSpace X] {B : Set X} (hB : MeasurableSet B) :
    Measurable (fun ν : Measure X => ν.restrict B) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.restrict_apply hA]
  exact Measure.measurable_coe (hA.inter hB)

theorem density_meas {X : Type*} [MeasurableSpace X] {u : X → ℝ → ℝ≥0}
    (hu : Measurable (Function.uncurry u)) :
    Measurable (fun w => densityFinite (u w)) := by
  have hm : Measurable (fun w => Paths.densityMeasure (u w)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Paths.densityMeasure,withDensity_apply _ hA]
    have h : Measurable (fun z : X × ℝ => ((u z.1 z.2 : ℝ≥0) : ℝ≥0∞)) :=
      (show Measurable (fun r : ℝ≥0 => (r:ℝ≥0∞)) from by fun_prop).comp hu
    exact h.lintegral_prod_right'
  exact safe_meas.comp hm

theorem order_iff (U Y : FM) :
    (Y : Measure ℝ) ≤ U ↔ Local18.Focus.variationState U Y + Y = U := by
  constructor
  · intro h
    let u := (U : Measure ℝ) - (Y : Measure ℝ)
    let _ : IsFiniteMeasure u := isFiniteMeasure_of_le _ Measure.sub_le
    have eu : u + (Y : Measure ℝ) = U := Measure.sub_add_cancel_of_le h
    have e : (U : Measure ℝ).toSignedMeasure - (Y : Measure ℝ).toSignedMeasure =
        u.toSignedMeasure := by
      rw [← Measure.toSignedMeasure_congr eu, Measure.toSignedMeasure_add, add_sub_cancel_right]
    apply Subtype.ext
    change ((U : Measure ℝ).toSignedMeasure - (Y : Measure ℝ).toSignedMeasure).totalVariation +
      (Y : Measure ℝ) = U
    rw [e, SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure, eu]
  · intro h
    conv_rhs => rw [← h]
    exact Measure.le_add_left le_rfl

theorem order_meas {X : Type*} [MeasurableSpace X] {U Y : X → FM}
    (mu : Measurable U) (my : Measurable Y) :
    MeasurableSet {x | (Y x : Measure ℝ) ≤ U x} := by
  simp only [order_iff]
  exact measurableSet_eq_fun ((Local18.Focus.variationMeas mu my).add my) mu

def past (H : Set ℝ) (k : ℕ) (t : ℝ≥0) (ν : Measure Point) : Tape :=
  safe ((ν.restrict (spatialSide H)).restrict (sector k t))

def lower (H : Set ℝ) (d : ℝ) (k : ℕ) (t : ℝ≥0)
    (p : Absorption.Scheme) (β : FM) (ν : Measure Point) : FM :=
  densityFinite fun x => (killedField H d p β (past H k t ν) t x).toNNReal

theorem lower_meas {H : Set ℝ} (mh : MeasurableSet H) (d : ℝ) (k : ℕ) (t : ℝ≥0)
    (p : Absorption.Scheme) (β : FM) : Measurable (lower H d k t p β) := by
  have mp : Measurable (past H k t) := safe_meas.comp
    ((rmeas (sector_meas k t)).comp (rmeas (spatialSide_meas mh)))
  apply density_meas
  exact measurable_real_toNNReal.comp ((killed_field_meas H d p β mh).comp
    (f:=fun z : Measure Point × ℝ => (past H k t z.1, (t:ℝ), z.2))
    ((mp.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))

theorem past_eq {H : Set ℝ} (mh : MeasurableSet H) {k : ℕ} {t : ℝ≥0}
    {ν : Measure Point} (hv : Boxes k ν) :
    (past H k t ν : Measure Point).restrict (earlierH H t) =
      (history k ν t : Measure Point).restrict (earlierH H t) := by
  have eq : (ν.restrict (spatialSide H)).restrict (sector k t) =
      (history k ν t : Measure Point).restrict (spatialSide H) := by
    change _ = ((clean k ν).restrict (sector k t)).restrict (spatialSide H)
    rw [clean_eq hv,Measure.restrict_restrict (sector_meas k t),
      Measure.restrict_restrict (spatialSide_meas mh), inter_comm]
  unfold past safe
  rw [eq]
  erw [dite_eq_left (by infer_instance : IsFiniteMeasure ((history k ν t : Measure Point).restrict (spatialSide H)))]
  change ((history k ν t : Measure Point).restrict (spatialSide H)).restrict (earlierH H t) = _
  rw [Measure.restrict_restrict (earlierH_meas mh t),
    inter_eq_self_of_subset_left (show earlierH H t ⊆ spatialSide H from fun z hz => hz.2)]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {α : Unified.Stable.Index} {k : ℕ}
    (D : MarkedPRM α P F) (L : Layer α k)
theorem obs_meas : Measurable (Driven.observed D L) :=
  (Measure.measurable_map _ (relabel_meas L)).comp
    ((rmeas (markSet_meas L)).comp (Measure.measurable_of_measurable_coe _ D.eval))

variable {H : Set ℝ} {d : ℝ} {t : ℝ≥0} {γ a : ℝ} (hk : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1)
local notation "p" => recipe L (Scheme.power (α:=α.val)) hk hg
theorem lower_ae (β : FM) (mh : MeasurableSet H) (ht : 0 < t) :
    (fun ω => lower H d k t p β (Driven.observed D L ω)) =ᵐ[P]
      killedMeasure (H:=H) (d:=d) D L β hk hg t := by
  filter_upwards [(boxes D L).1] with ω hw
  change densityFinite _ = densityFinite _
  congr 1
  funext x
  exact congrArg Real.toNNReal (killed_field_past (d:=d) p β mh (past_eq mh hw) (NNReal.coe_pos.mpr ht) x)


variable {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ}
variable [F.IsComplete P] (σ : FM)
local notation "U0" => rawPath D L σ (Scheme.power (α:=a)) hk hg
local notation "β" => restrictStart σ H
local notation "K" => lower H d k t p β
local notation "Y" => killedMeasure (H:=H) (d:=d) D L β hk hg

omit [IsProbabilityMeasure P] in
theorem transfer {X : Type*} [MeasurableSpace X] {w : Ξ → X} {w' : Ω → X}
    (mw : Measurable w) (mw' : Measurable w') (hl : Q.map w = P.map w')
    {f : X → FM} (mf : Measurable f) :
    (Q.bind fun ξ => (f (w ξ)).toMeasure) = (P.bind fun ω => (f (w' ω)).toMeasure) := by
  have me : Measurable (fun x => (f x).toMeasure) := measurable_subtypeVal.comp mf
  rw [← Measure.bind_map mw.aemeasurable me.aemeasurable, hl,
    Measure.bind_map mw'.aemeasurable me.aemeasurable]

theorem one_law (side : H = Ioi d ∨ H = Iio d) (h : Admissible a γ) (ht : 0 < t)
    {U : Ξ → FM} {A : Ξ → Measure Point} (mu : Measurable U) (ma : Measurable A)
    (hl : Q.map (fun ξ => (U ξ,A ξ)) = P.map (fun ω => (U0 t ω,Driven.observed D L ω))) :
    (∀ᵐ ξ ∂Q, (K (A ξ)).toMeasure ≤ (U ξ).toMeasure) ∧
      (Q.bind fun ξ => (U ξ).toMeasure) = (spread σ (NNReal.coe_pos.mpr ht)).toMeasure ∧
      (Q.bind fun ξ => (K (A ξ)).toMeasure) = (killedSpread H d β t).toMeasure := by
  have mh := (Group15V2.Halfline.open_side side).measurableSet
  have mk := lower_meas mh d k t p β
  have mw := mu.prodMk ma
  have mw' := ((raw_adapted D L σ (Scheme.power (α:=a)) hk hg h t).mono (F.le _) le_rfl).prodMk (obs_meas D L)
  have he := lower_ae (d:=d) D L hk hg β mh ht
  refine ⟨?_,?_,?_⟩
  · have ms : MeasurableSet {q : FM × Measure Point | (K q.2).toMeasure ≤ q.1.toMeasure} :=
      order_meas measurable_fst (mk.comp measurable_snd)
    have hgood : ∀ᵐ q ∂Q.map (fun ξ => (U ξ,A ξ)), (K q.2).toMeasure ≤ q.1.toMeasure := by
      rw [hl]
      apply (ae_map_iff mw'.aemeasurable ms).mpr
      filter_upwards [he,paired_lower_order_selected D D L σ hk hg side
        (ae_of_all _ (fun _ => rfl)) ht] with ω hw ho
      rw [show K (Driven.observed D L ω) = Y t ω from hw]
      exact ho.1
    exact (ae_map_iff mw.aemeasurable ms).mp hgood
  · exact (transfer mw mw' hl measurable_fst).trans (raw_mean_measure D L σ (Scheme.power (α:=a)) hk hg h ht)
  · refine (transfer mw mw' hl (mk.comp measurable_snd)).trans ?_
    refine Eq.trans (Measure.bind_congr_right ?_) (killed_mean_measure_all D L β hk hg side
      (restrictStart_support σ mh) (restrictStart_le σ H) h ht)
    exact he.mono fun _ e => congrArg (fun f : FM => f.toMeasure) e

/-- Only the joint marginal law of the path at t and its own selected array
is prescribed. The coupling space Ξ needs no PRM, filtration, or extension. -/
theorem arbitrary_coupling (side : H = Ioi d ∨ H = Iio d) (h : Admissible a γ) (ht : 0 < t)
    {U V : Ξ → FM} {A A' : Ξ → Measure Point}
    (mu : Measurable U) (mv : Measurable V) (ma : Measurable A) (ma' : Measurable A')
    (hu : Q.map (fun ξ => (U ξ,A ξ)) = P.map (fun ω => (U0 t ω,Driven.observed D L ω)))
    (hv : Q.map (fun ξ => (V ξ,A' ξ)) = P.map (fun ω => (U0 t ω,Driven.observed D L ω)))
    (hc : ∀ᵐ ξ ∂Q, (A ξ).restrict (spatialSide H) = (A' ξ).restrict (spatialSide H))
    {g : ℝ → ℝ} {B : ℝ} (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B) :
    (∫ ξ, ∫ x, g x ∂((U ξ : Measure ℝ).toSignedMeasure - (V ξ : Measure ℝ).toSignedMeasure).totalVariation ∂Q) ≤
      2 * ((∫ y, Pfree t g y ∂σ) - ∫ y, Pkilled H d t (H.indicator g) y ∂β) := by
  obtain ⟨ou,eu,ey⟩ := one_law D L hk hg σ side h ht mu ma hu
  obtain ⟨ov,ev,-⟩ := one_law D L hk hg σ side h ht mv ma' hv
  have mk := lower_meas (Group15V2.Halfline.open_side side).measurableSet d k t p β
  rw [← free_spread_literal mg pg bg σ (NNReal.coe_pos.mpr ht),
    ← killed_spread_literal side mg pg bg β t]
  refine halfline_loss_reduce mg pg bg mu mv (mk.comp ma) ?_ eu ev ey
  filter_upwards [ou,ov,hc] with ξ h1 h2 he
  refine ⟨h1,?_⟩
  have e : K (A ξ) = K (A' ξ) := by
    unfold lower past
    rw [he]
  rw [Function.comp_apply,e]
  exact h2
end SHEClosed.Actual.Takeover.Halfline.Marginal
namespace SHEClosed.Actual.Takeover.Halfline.Marginal
attribute [local instance] measure_borel measure_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {α : Unified.Stable.Index} {n : ℕ} (D : MarkedPRM α P F)
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ}
    (σ : FiniteMeasure ℝ) (hn : 2 ≤ n) {γ : ℝ} {H : Set ℝ} {d : ℝ} {t : ℝ≥0}

theorem halfline_mark_loss_stable_law (side : H = Ioi d ∨ H = Iio d) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    {U V : Paths.Process Ξ} {A A' : Ξ → Measure Point}
    (mu : Measurable (U t)) (mv : Measurable (V t)) (ma : Measurable A) (ma' : Measurable A')
    (hu : Q.map (fun ξ => (U t ξ,A ξ)) = P.map (fun ω => (
      rawPath D (truncated α (by omega : 0 < n)) σ (Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg') t ω,
      Driven.observed D (truncated α (by omega : 0 < n)) ω)))
    (hv : Q.map (fun ξ => (V t ξ,A' ξ)) = P.map (fun ω => (
      rawPath D (truncated α (by omega : 0 < n)) σ (Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg') t ω,
      Driven.observed D (truncated α (by omega : 0 < n)) ω)))
    (hc : ∀ᵐ ξ ∂Q, (A ξ).restrict (spatialSide H) = (A' ξ).restrict (spatialSide H))
    {g : ℝ → ℝ} {B : ℝ} (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B) :
    (∫ ξ, ∫ x, g x ∂((U t ξ : Measure ℝ).toSignedMeasure - (V t ξ : Measure ℝ).toSignedMeasure).totalVariation ∂Q) ≤
      2 * ((∫ y, Pfree t g y ∂σ) - ∫ y, Pkilled H d t (H.indicator g) y ∂restrictStart σ H) :=
  arbitrary_coupling D (truncated α (by omega)) (by omega) (stable_range α hg hg') σ side
    (a:=α.val) ⟨α.property.1,α.property.2.le,hg,hg'⟩ ht mu mv ma ma' hu hv hc mg pg bg

theorem halfline_mark_loss_gaussian_law (side : H = Ioi d ∨ H = Iio d) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (ht : 0 < t)
    {U V : Paths.Process Ξ} {A A' : Ξ → Measure Point}
    (mu : Measurable (U t)) (mv : Measurable (V t)) (ma : Measurable A) (ma' : Measurable A')
    (hu : Q.map (fun ξ => (U t ξ,A ξ)) = P.map (fun ω => (
      rawPath D (atomic α (by omega : 0 < n)) σ (Scheme.power (α:=2)) (by omega) (white_range hg hg') t ω,
      Driven.observed D (atomic α (by omega : 0 < n)) ω)))
    (hv : Q.map (fun ξ => (V t ξ,A' ξ)) = P.map (fun ω => (
      rawPath D (atomic α (by omega : 0 < n)) σ (Scheme.power (α:=2)) (by omega) (white_range hg hg') t ω,
      Driven.observed D (atomic α (by omega : 0 < n)) ω)))
    (hc : ∀ᵐ ξ ∂Q, (A ξ).restrict (spatialSide H) = (A' ξ).restrict (spatialSide H))
    {g : ℝ → ℝ} {B : ℝ} (mg : Measurable g) (pg : ∀ x, 0 ≤ g x) (bg : ∀ x, g x ≤ B) :
    (∫ ξ, ∫ x, g x ∂((U t ξ : Measure ℝ).toSignedMeasure - (V t ξ : Measure ℝ).toSignedMeasure).totalVariation ∂Q) ≤
      2 * ((∫ y, Pfree t g y ∂σ) - ∫ y, Pkilled H d t (H.indicator g) y ∂restrictStart σ H) :=
  arbitrary_coupling D (atomic α (by omega)) (by omega) (white_range hg hg') σ side
    (a:=2) ⟨by norm_num,le_rfl,hg,hg'⟩ ht mu mv ma ma' hu hv hc mg pg bg

end SHEClosed.Actual.Takeover.Halfline.Marginal
