import SchemeVersions
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem Group17.StableArray

/-! Use the V8 weak identity already imposed on an approximating field.
The field, its original predictable representative, the PRM and the array
are kept together. An auxiliary marking can be used solely to prove an
estimate on this same sample space. -/

def physicalRate (k : ℕ) : Measure Point :=
  ((volume : Measure ℝ).comap NNReal.toReal).prod
    (volume.prod (ENNReal.ofReal (2*(k:ℝ)^2) • Measure.dirac (1/(k:ℝ))))

def physicalSheet {Ω : Type*} (N : Ω → Measure Point) (ν : Measure Point)
    (ω : Ω) : Sheets :=
  fun i => finiteNoise N ν (fun _ z => max z.2.2 0) (rationalTest i) ω

def physicalIntegral {Ω : Type*} {a : ℝ} (k : ℕ) (N : Ω → Measure Point) (ν : Measure Point)
    (b : Scheme a) (γ : ℝ) (u : Paths.Field Ω) : Test → Ω → ℝ :=
  finiteNoise N ν (marked b γ k u)

section Single
variable {Ω U : Type*} [m : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure U} [IsProbabilityMeasure R]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 mU}
    {π : U → Ω} {N : Ω → Measure Point} {k : ℕ} {δ : Index}
    {γ : ℝ} {u : Paths.Field Ω} {X : Ω → Space}

omit [IsProbabilityMeasure P] in
theorem physical_record (P : Measure Ω) (N : Ω → Measure Point) (ν : Measure Point)
    (C : Ω → Counts) :
    Recorded P gridIndex (fun ω => pack (physicalSheet N ν ω,C ω)) N ν := by
  intro n p hp
  filter_upwards with ω
  rw [grid_eval _ n p hp]
  change Limit.trace N ν n p ω = physicalSheet N ν ω (tileSheet n p hp)
  rw [physicalSheet,rationalTest_tile]
  rfl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem projection_ae (prob : ∀ E : Set Ω, R (π ⁻¹' E) = P E) {A : Ω → Prop} :
    (∀ᵐ z ∂R, A (π z)) ↔ ∀ᵐ ω ∂P, A ω := by
  rw [ae_iff,ae_iff,← prob {ω | ¬ A ω}]
  rfl

omit [IsProbabilityMeasure P] in
/-- Outer-probability preservation descends measurability even when the
probability space of the given PRM has no standard Borel presentation. -/
theorem projection_real (prob : ∀ E : Set Ω, R (π ⁻¹' E) = P E) {f : Ω → ℝ}
    (h : AEMeasurable (f ∘ π) R) : AEMeasurable f P := by
  apply NullMeasurable.aemeasurable
  intro B hB
  let E := f ⁻¹' B
  have hm : NullMeasurableSet (π ⁻¹' E) R := h.nullMeasurable hB
  have hh : (π ⁻¹' E) =ᵐ[R] (π ⁻¹' toMeasurable P E) :=
    ae_eq_of_subset_of_measure_ge (preimage_mono (subset_toMeasurable P E))
      (by rw [prob,prob,measure_toMeasurable]) hm (measure_ne_top _ _)
  refine ⟨toMeasurable P E,measurableSet_toMeasurable _ _,?_⟩
  exact (projection_ae prob (A := fun ω => ω ∈ E ↔ ω ∈ toMeasurable P E)).mp hh

def fieldAt (π : U → Ω) (u : Paths.Field Ω) : Paths.Field U := fun t z => u t (π z)

theorem fieldAt_pred (past : ∀ t, Measurable[G t,F t] π)
    (hu : Paths.PredictableField F.predictable u) :
    Paths.PredictableField G.predictable (fieldAt π u) := by
  have ht : Measurable[G.predictable,F.predictable]
      (fun z : ℝ≥0 × U => (z.1,π z.2)) := by
    rw [measurable_iff_comap_le]
    refine MeasurableSpace.comap_le_iff_le_map.2
      (measurableSpace_le_predictable_of_measurableSet (𝓕:=F) ?_ ?_)
    · intro A hA
      exact measurableSet_predictable_singleton_bot_prod (𝓕:=G) (past ⊥ hA)
    · intro t A hA
      exact measurableSet_predictable_Ioi_prod (𝓕:=G) (i:=t) (past t hA)
  exact Measurable.comp hu (ht.prodMap
    (show Measurable[borel ℝ,borel ℝ] (id : ℝ → ℝ) from measurable_id))

omit m in
/-- One event for the entire noise array, every deterministic multiplier
and the complete finite weak trace, with the original values at the atoms. -/
theorem physical_match (D : MarkedPRM δ R G) (hk : 0 < k)
    (same : ∀ᵐ z ∂R, N (π z) = select (atomic δ hk) (D.N z))
    (b : Scheme 2) (γ : ℝ) (u : Paths.Field Ω) :
    ∀ᵐ z ∂R, physicalSheet N (physicalRate k) (π z) = finiteSheet D (atomic δ hk) z ∧
      (∀ g, physicalIntegral k N (physicalRate k) b γ u g (π z) =
        pre D (atomic δ hk) b γ (fieldAt π u) g z) ∧
      ∀ f t, finiteTrace N (physicalRate k) (marked b γ k u) f (π z) t =
        finiteTrace (Driven.observed D (atomic δ hk)) (select (atomic δ hk) (intensity δ))
          (marked b γ k (fieldAt π u)) f z t := by
  filter_upwards [same] with z hz
  constructor
  · funext i
    simp only [physicalSheet,finiteSheet,finiteNoise,Driven.observed,hz,atomic_intensity,physicalRate]
  constructor
  · intro g
    simp only [physicalIntegral,pre,finiteNoise,hz,atomic_intensity,physicalRate]
    rfl
  intro f t
  simp only [finiteTrace,Driven.observed,hz,atomic_intensity,physicalRate]
  rfl

/-- This predicate concerns one finite noise at one scale. It makes no
reference to any limiting noise, limiting field or limit in distribution. -/
def AtomicControl (P : Measure Ω) (k : ℕ) (N : Ω → Measure Point)
    (b : Scheme 2) (γ : ℝ) (X : Ω → Space) (u : Paths.Field Ω) : Prop :=
  ((∀ᵐ ω ∂P, Boxes k (N ω)) ∧ Boxes k (physicalRate k)) ∧
  ∀ T : ℕ, ∀ g, Good g → Within T g →
    AEMeasurable (physicalIntegral k N (physicalRate k) b γ u g) P ∧
    ∀ ε : ℝ, 0 < ε → ∀ η d : ℝ≥0∞, modulus ε (2 * d^(2:ℝ) + d) ≤ η →
      Accurate P gridIndex b γ g read T X (packWhite ∘ physicalSheet N (physicalRate k))
        (physicalIntegral k N (physicalRate k) b γ u g) (part b γ g read k) ε η d

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem project_tail (prob : ∀ E : Set Ω, R (π ⁻¹' E) = P E)
    {A : Ω → ArrayR} {J : Ω → ℝ} {J' : U → ℝ}
    {b : Scheme 2} {g : Test} {ε : ℝ} {η d : ℝ≥0∞} {T : ℕ}
    {w : Space → Plane → ℝ} (hi : J ∘ π =ᵐ[R] J')
    (h : Accurate R gridIndex b γ g read T (X ∘ π) (A ∘ π) J' w ε η d) :
    Accurate P gridIndex b γ g read T X A J w ε η d := by
  intro K m he
  let E : Set Ω := {ω | d ≤ gap 2 T (w (X ω)) (stencil b γ g read T K m (X ω))}
  let V := fun ω => proxy gridIndex b γ g read T K m (X ω,A ω)
  let L : Set Ω := {ω | ε < |J ω - V ω|}
  let L' : Set U := {z | ε < |J' z - V (π z)|}
  have hE : R (π ⁻¹' E) ≤ d := (prob E).trans_le he
  have hL : R L' ≤ η := h K m hE
  have hs : (π ⁻¹' L) ≤ᵐ[R] L' := by
    filter_upwards [hi] with z hz
    change ε < |J (π z) - V (π z)| → ε < |J' z - V (π z)|
    exact fun h => (show J (π z) = J' z from hz) ▸ h
  exact (prob L).symm.trans_le ((measure_mono_ae hs).trans hL)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem project_rep {E : Type*} {Z : Ω → E} {r : E → ℝ≥0 → ℝ → ℝ≥0}
    (prob : ∀ E : Set Ω, R (π ⁻¹' E) = P E)
    (hx : represents P r Z u) : represents R r (Z ∘ π) (fieldAt π u) := by
  let A : Ω → Prop := fun ω => ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    r (Z ω) t.toNNReal =ᵐ[volume] u t.toNNReal ω
  have h : ∀ᵐ ω ∂P, A ω := hx
  have t : ∀ᵐ z ∂R, A (π z) := (projection_ae (π:=π) (A:=A) prob).mpr h
  exact t

omit [IsProbabilityMeasure P] in
theorem project_control (prob : ∀ E : Set Ω, R (π ⁻¹' E) = P E)
    {b : Scheme 2} (hc : AtomicControl R k (N ∘ π) b γ (X ∘ π) (fieldAt π u)) :
    AtomicControl P k N b γ X u := by
  refine ⟨⟨(projection_ae prob (A := fun ω => Boxes k (N ω))).mp hc.1.1,hc.1.2⟩,?_⟩
  intro T g hg ht
  let J := physicalIntegral k N (physicalRate k) b γ u g
  obtain ⟨hm,ha⟩ := hc.2 T g hg ht
  refine ⟨projection_real (f:=J) prob hm,?_⟩
  intro ε hε η d hl
  apply project_tail (π:=π) (A:=packWhite ∘ physicalSheet N (physicalRate k))
    (J:=J) (J':=J ∘ π) (X:=X) prob EventuallyEq.rfl
  exact ha ε hε η d hl

omit [IsProbabilityMeasure P] in
theorem record_of_same (D : MarkedPRM δ R G) (hk : 0 < k) {M : U → Measure Point}
    (same : ∀ᵐ z ∂R, M z = select (atomic δ hk) (D.N z)) :
    Recorded R gridIndex (packWhite ∘ physicalSheet M (physicalRate k))
      (fun z => select (atomic δ hk) (D.N z)) (select (atomic δ hk) (intensity δ)) := by
  intro n p hp
  filter_upwards [same, physical_record R M (physicalRate k) (fun _ => 0) n p hp] with z hz h
  change Limit.trace M (physicalRate k) n p z =
    packWhite (physicalSheet M (physicalRate k) z) (gridIndex n p) at h
  refine Eq.trans ?_ h
  simp only [Limit.trace,finiteNoise,hz,atomic_intensity,physicalRate]

variable [G.IsComplete R] [G.IsRightContinuous]

omit [IsProbabilityMeasure P] in
theorem control_of_same (D : MarkedPRM δ R G) (hk : 0 < k) {M : U → Measure Point}
    (same : ∀ᵐ z ∂R, M z = select (atomic δ hk) (D.N z))
    (b : Scheme 2) (h : Admissible 2 γ)
    {w : Paths.Field U} {Y : U → Space}
    (hp : Paths.PredictableField G.predictable w) (hy : represents R read Y w) :
    AtomicControl R k M b γ Y w := by
  let L := atomic δ hk
  have hd := record_of_same D hk same
  constructor
  · have hb := Limit.boxes D L
    refine ⟨?_,?_⟩
    · filter_upwards [same,hb.1] with z hz hbox
      rw [hz]
      exact hbox
    · simpa only [L,atomic_intensity,physicalRate] using hb.2
  intro T g hg ht
  let J := physicalIntegral k M (physicalRate k) b γ w g
  have hi : J =ᵐ[R] pre D L b γ w g := by
    filter_upwards [same] with z hz
    simp only [J,physicalIntegral,pre,finiteNoise,hz,L,atomic_intensity,physicalRate]
  refine ⟨(pre_meas D L b h hg ht hp).aemeasurable.congr hi.symm,?_⟩
  intro ε hε η d hl
  apply project_tail (π:=id) (R:=R) (A:=packWhite ∘ physicalSheet M (physicalRate k))
    (J:=J) (J':=pre D L b γ w g) (X:=Y) (fun _ => rfl) hi
  exact pre_accurate (D:=D) (X:=Y) (N:=T) (idx:=gridIndex) L hd b h hg ht coords hy hp
    (by norm_num : (2:ℝ≥0∞) ≠ ∞) (atomic_scale δ hk) hε hl

omit [IsProbabilityMeasure P] in
theorem control_of_projection (D : MarkedPRM δ R G) (hk : 0 < k)
    (prob : ∀ E : Set Ω, R (π ⁻¹' E) = P E)
    (past : ∀ t, Measurable[G t,F t] π)
    (same : ∀ᵐ z ∂R, N (π z) = select (atomic δ hk) (D.N z))
    (b : Scheme 2) (h : Admissible 2 γ)
    (hu : Paths.PredictableField F.predictable u) (hx : represents P read X u) :
    AtomicControl P k N b γ X u := by
  refine project_control (π:=π) (R:=R) prob ?_
  refine control_of_same (M:=N ∘ π) (Y:=X ∘ π) (w:=fieldAt π u)
    D hk same b h (fieldAt_pred (π:=π) past hu) ?_
  exact project_rep (r:=read) (Z:=X) (u:=u) (π:=π) prob hx

end Single

/-- The signed mark convention on the original finite measure. -/
def originalRead (ν : Measure Point) (r : ℝ≥0 → ℝ → ℝ) (g : Test) :=
  ∫ z, g (z.1,z.2.1) * (r z.1 z.2.1 * z.2.2) ∂ν

def originalIntegral {Ω : Type*} {a : ℝ} (k : ℕ) (N : Ω → Measure Point) (ν : Measure Point)
    (b : Scheme a) (γ : ℝ) (u : Paths.Field Ω) (g : Test) (ω : Ω) :=
  let r := fun t y => (Conditional.coefficient b γ k y (u t ω y)).toReal
  originalRead (N ω) r g - originalRead ν r g

def originalSheet {Ω : Type*} (N : Ω → Measure Point) (ν : Measure Point) (ω : Ω) : Sheets :=
  fun i => (∫ z, rationalTest i (z.1,z.2.1) * z.2.2 ∂N ω) -
    ∫ z, rationalTest i (z.1,z.2.1) * z.2.2 ∂ν

def originalMarks (ν : Measure Point) := ∀ᵐ z ∂ν, (0:ℝ) ≤ z.2.2

theorem selected_marks_nonneg {δ : Index} {q : ℕ} (L : Layer δ q) (ν : Measure Point) :
    originalMarks (select L ν) := by
  apply (ae_map_iff (relabel_meas L).aemeasurable
    (measurableSet_le measurable_const (measurable_snd.comp measurable_snd))).mpr
  filter_upwards [ae_restrict_mem (markSet_meas L)] with p hp
  exact (L.limits _ hp.2.2).1

theorem original_agrees {Ω : Type*} {a : ℝ} (k : ℕ) (N : Ω → Measure Point)
    (ν : Measure Point) (b : Scheme a) (γ : ℝ) (u : Paths.Field Ω)
    (ω : Ω) (hN : originalMarks (N ω)) (hν : originalMarks ν) :
    originalSheet N ν ω = physicalSheet N ν ω ∧
    ∀ g, originalIntegral k N ν b γ u g ω = physicalIntegral k N ν b γ u g ω := by
  constructor
  · funext i
    refine congrArg₂ (· - ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
    · filter_upwards [hN] with z hz
      simp only [max_eq_left hz]
    · filter_upwards [hν] with z hz
      simp only [max_eq_left hz]
  · intro g
    refine congrArg₂ (· - ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
    · filter_upwards [hN] with z hz
      simp only [marked,max_eq_left hz]
    · filter_upwards [hν] with z hz
      simp only [marked,max_eq_left hz]

open scoped CompactlySupported

/-- This is just the finite, weak, tested identity in the V8 definition.
No Hilbert-to-pointwise implication and no equation at an exceptional time
is required. The integrals are ordinary sums minus their compensators. -/
def OriginalWeak {Ω : Type*} [MeasurableSpace Ω] {a : ℝ} (P : Measure Ω)
    (μ : FiniteMeasure ℝ) (k : ℕ) (N : Ω → Measure Point) (ν : Measure Point)
    (b : Scheme a) (γ : ℝ) (u : Paths.Field Ω) :=
  ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P,
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
    (∫ y, (u t.toNNReal ω y : ℝ) * f y) = (∫ y, HeatStart.evolve μ (1 / (k:ℝ)) y * f y) +
      1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (u s.toNNReal ω y : ℝ) * deriv (deriv f) y) +
      originalIntegral k N ν b γ u (block 0 t.toNNReal f) ω

theorem OriginalWeak.stage {Ω : Type*} [MeasurableSpace Ω] {a : ℝ} {P : Measure Ω}
    {μ : FiniteMeasure ℝ} {k : ℕ} {N : Ω → Measure Point} {ν : Measure Point}
    {b : Scheme a} {γ : ℝ} {u : Paths.Field Ω}
    (eq : OriginalWeak P μ k N ν b γ u)
    (hN : ∀ᵐ ω ∂P, originalMarks (N ω)) (hν : originalMarks ν) :
    StageEq P μ k N ν b γ u := by
  intro f hf
  filter_upwards [hN,eq f hf] with ω hw he
  filter_upwards [he] with t ht
  rw [(original_agrees k N ν b γ u ω hw hν).2 (block 0 t.toNNReal f)] at ht
  exact ht

theorem projection_marks {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {P : Measure Ω} {R : Measure U} [IsProbabilityMeasure R]
    {G : Filtration ℝ≥0 mU} {δ : Index} (D : MarkedPRM δ R G)
    {k : ℕ} (hk : 0 < k) {N : Ω → Measure Point} {π : U → Ω}
    (prob : ∀ E : Set Ω, R (π ⁻¹' E) = P E)
    (same : ∀ᵐ z ∂R, N (π z) = select (atomic δ hk) (D.N z)) :
    (∀ᵐ ω ∂P, originalMarks (N ω)) ∧ originalMarks (physicalRate k) := by
  refine ⟨(projection_ae prob (A := fun ω => originalMarks (N ω))).mp ?_,?_⟩
  · filter_upwards [same] with z hz
    rw [hz]
    exact selected_marks_nonneg _ _
  · simpa only [atomic_intensity,physicalRate] using
      selected_marks_nonneg (atomic δ hk) (intensity δ)

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space}

variable {u : ∀ n, Paths.Field (Ωn n)}

/-- The only *convergence* input is on the field and the complete finite
noise array. The finite weak equation is part of the V8 definition. -/
theorem gaussian_of_control (W : WhiteNoise P F)
    (N : ∀ n, Ωn n → Measure Point) (μ : FiniteMeasure ℝ)
    (hk : Tendsto k atTop atTop) (b : Scheme 2) (h : Admissible 2 γ)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : ∀ n, StageEq (Pn n) μ (k n) (N n) (physicalRate (k n)) b γ (u n))
    (ctl : ∀ n, AtomicControl (Pn n) (k n) (N n) b γ (X n) (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (X n ω,physicalSheet (N n) (physicalRate (k n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P X Z (fun n => physicalSheet (N n) (physicalRate (k n))) (whiteSheet W)
        (fun n => physicalIntegral (k n) (N n) (physicalRate (k n)) b γ (u n)) hw.noise ∧
      Recovered P F 2 μ v hw.noise := by
  let Dn := fun n => packWhite ∘ physicalSheet (N n) (physicalRate (k n))
  let A := packWhite ∘ whiteSheet W
  let J := fun n => physicalIntegral (k n) (N n) (physicalRate (k n)) b γ (u n)
  have loc := represented_local coords hz hv
  obtain ⟨hw,hi⟩ := realized_white W b h.power h.sub hv loc
  have ha : ApproxLaw Pn P X Z Dn A J hw.noise := by
    intro T _ g hg ht
    have l : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop
        (fun ω => (Z ω,A ω)) Pn P := encode_law packWhite_cont law
    refine transport l (fun n => ((ctl n).2 T g hg ht).1)
      ((hw.noise_adapted hg T).mono (F.le _) le_rfl).aemeasurable
      gridIndex b h hg coords T hk ?_ ?_
    · intro ε hε η hη
      obtain ⟨d,hd,hmod⟩ := modulus_small (zero_lt_one.trans h.lower)
        (by norm_num : (2:ℝ≥0∞) ≠ ∞) hε hη
      exact ⟨d,hd,fun n => ((ctl n).2 T g hg ht).2 ε hε η d hmod⟩
    · intro ε hε η hη
      obtain ⟨d,hd,h1,hmod⟩ := white_small hε hη
      exact ⟨d,hd,change_paths b γ g coords hz hv (Or.inr ⟨rfl,rfl⟩)
        (white_accurate b h hv hw (white_record_full W) hg T hε h1 hmod)⟩
  exact ⟨hw,decode_law (e := packWhite) (d := Prod.fst ∘ unpack)
      (continuous_fst.comp unpack_cont) sheet_unpack ha,
    scheme_chain X Z read Dn A μ k hk N (fun n => physicalRate (k n))
      u b h.power h.sub hv loc hi coords.toL1Read hz Fn hu hx
      (fun n => (ctl n).1) (fun f hf n => eq n f hf) ha⟩

def restrictMarks (k : ℕ) (N : Measure Point) : Measure Point :=
  N.restrict (univ ×ˢ univ ×ˢ Icc (1/(k:ℝ)) (k:ℝ))

theorem select_restrict (δ : Index) {q : ℕ} (hq : 0 < q) (N : Measure Point) :
    select (truncated δ hq) N = restrictMarks q N := Measure.map_id

def stablePhysical {Ω : Type*} (k : ℕ) (N : Ω → Measure Point) (α : Index) (ω : Ω) :
    JointData :=
  (physicalSheet (fun z => restrictMarks k (N z)) (restrictMarks k (intensity α)) ω,
   pointCounts (N ω))

def stablePhysicalLimit (D : MarkedPRM α P F) (ω : Ω) : JointData :=
  ((fullArray D .all ω).1,pointCounts (D.N ω))

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem stablePhysicalLimit_ae (D : MarkedPRM α P F) :
    stablePhysicalLimit D =ᵐ[P] fullArray D .all := by
  filter_upwards [count_versions D] with ω he
  exact Prod.ext rfl he

variable [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]

/-- Stable finite PRMs are restrictions of the given full noise. Both
counts below are literal evaluations on that full noise. -/
theorem stable_physical (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 2 ≤ k n) (hk : Tendsto k atTop atTop) (b : Scheme α.val)
    (hg : 1 / α.val ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : ∀ n, StageEq (Pn n) μ (k n) (fun ω => restrictMarks (k n) ((B n).N ω))
      (restrictMarks (k n) (intensity α)) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,stablePhysical (k n) (B n).N α ω))
      atTop (fun ω => (Z ω,stablePhysicalLimit D ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      FullLaw Pn P X Z (fun n => stablePhysical (k n) (B n).N α) (stablePhysicalLimit D)
        (fun n => physicalIntegral (k n) (fun ω => restrictMarks (k n) ((B n).N ω))
          (restrictMarks (k n) (intensity α)) b γ (u n)) H ∧
      Recovered P F α.val μ v H := by
  have hpk (n) : 0 < k n := lt_of_lt_of_le (by decide : (0:ℕ) < 2) (hp n)
  let L := fun n => truncated α (hpk n)
  let Dn := fun n => pack ∘ stablePhysical (k n) (B n).N α
  let A := pack ∘ fullArray D .all
  have hγ : Admissible α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  have hd (n) : Recorded (Pn n) gridIndex (Dn n) (fun ω => select (L n) ((B n).N ω))
      (select (L n) (intensity α)) := by
    simp only [L,select_restrict]
    exact physical_record (Pn n) _ _ (fun ω => pointCounts ((B n).N ω))
  have he (n) : StageEq (Pn n) μ (k n) (fun ω => select (L n) ((B n).N ω))
      (select (L n) (intensity α)) b γ (u n) := by
    simpa only [L,select_restrict] using eq n
  have hl : TendstoInDistribution (fun n ω => (X n ω, Dn n ω)) atTop
      (fun ω => (Z ω,A ω)) Pn P :=
    encode_law pack_cont (pair_law_congr law (fun _ => EventuallyEq.rfl) (stablePhysicalLimit_ae D))
  obtain ⟨I,hi,_⟩ := stable_limit_ramps D b hg hg' hv (represented_local coords hz hv)
  let H := fun t g => I g t
  have hI : Realized P F α.val (amplitude b γ v) H := Or.inr ⟨α,D,rfl,hi⟩
  have ha := stable_approx (idx := gridIndex) (Dn := Dn) (A := A) (H := H)
    hpk hk b hγ coords hx hu B hd hz hv (stable_record_full D)
    (fun g hg0 => ⟨(hi g hg0).1,(hi g hg0).2.1⟩) hl
  refine ⟨H,hi,?_,recover_limit (B := B) (Dn := Dn) (A := A) L hk b hγ
    coords hx hu hz hv he hI ha⟩
  have hfull := decode_law (e := pack) unpack_cont unpack_pack
    (Yn := fun n => stablePhysical (k n) (B n).N α) (A := fullArray D .all) ha
  have hv' := hfull.congr_arrays (Yn' := fun n => stablePhysical (k n) (B n).N α)
    (fun _ => EventuallyEq.rfl) (stablePhysicalLimit_ae D).symm
  simpa only [pre,physicalIntegral,select_restrict] using hv'

def originalStable {Ω : Type*} (k : ℕ) (N : Ω → Measure Point) (α : Index) (ω : Ω) :
    JointData :=
  (originalSheet (fun z => restrictMarks k (N z)) (restrictMarks k (intensity α)) ω,
    pointCounts (N ω))

theorem stable_v8 (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 2 ≤ k n) (hk : Tendsto k atTop atTop) (b : Scheme α.val)
    (hg : 1 / α.val ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (eq : ∀ n, OriginalWeak (Pn n) μ (k n) (fun ω => restrictMarks (k n) ((B n).N ω))
      (restrictMarks (k n) (intensity α)) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,originalStable (k n) (B n).N α ω))
      atTop (fun ω => (Z ω,stablePhysicalLimit D ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      FullLaw Pn P X Z (fun n => originalStable (k n) (B n).N α) (stablePhysicalLimit D)
        (fun n => originalIntegral (k n) (fun ω => restrictMarks (k n) ((B n).N ω))
          (restrictMarks (k n) (intensity α)) b γ (u n)) H ∧
      Recovered P F α.val μ v H := by
  have hn (n) (ν : Measure Point) : originalMarks (restrictMarks (k n) ν) := by
    have q : 0 < k n := lt_of_lt_of_le (by decide : (0:ℕ) < 2) (hp n)
    rw [← select_restrict α q]
    exact selected_marks_nonneg _ _
  have he (n) (ω : Ωn n) :=
    original_agrees (k n) (fun z => restrictMarks (k n) ((B n).N z))
      (restrictMarks (k n) (intensity α)) b γ (u n) ω (hn n _) (hn n _)
  have hs (n) : originalStable (k n) (B n).N α =ᵐ[Pn n]
      stablePhysical (k n) (B n).N α :=
    ae_of_all _ fun ω => Prod.ext (he n ω).1 rfl
  obtain ⟨H,hH,hL,hR⟩ := stable_physical D B μ hp hk b hg hg' hu hx
    (fun n => (eq n).stage (ae_of_all _ fun _ => hn n _) (hn n _)) hv hz
    (pair_law_congr law hs EventuallyEq.rfl)
  refine ⟨H,hH,?_,hR⟩
  intro T hT g hg0 ht
  refine (hL T hT g hg0 ht).congr (fun n => ?_) EventuallyEq.rfl
  filter_upwards [hs n] with ω hω
  exact Prod.ext (Prod.ext rfl hω.symm) ((he n ω).2 g).symm

end SHEClosed.Actual.PathSpace.Group08

#print axioms SHEClosed.Actual.PathSpace.Group08.projection_real
#print axioms SHEClosed.Actual.PathSpace.Group08.fieldAt_pred
#print axioms SHEClosed.Actual.PathSpace.Group08.physical_match
#print axioms SHEClosed.Actual.PathSpace.Group08.project_tail
#print axioms SHEClosed.Actual.PathSpace.Group08.project_rep
#print axioms SHEClosed.Actual.PathSpace.Group08.project_control
#print axioms SHEClosed.Actual.PathSpace.Group08.record_of_same
#print axioms SHEClosed.Actual.PathSpace.Group08.control_of_same
#print axioms SHEClosed.Actual.PathSpace.Group08.control_of_projection
#print axioms SHEClosed.Actual.PathSpace.Group08.original_agrees
#print axioms SHEClosed.Actual.PathSpace.Group08.OriginalWeak.stage
#print axioms SHEClosed.Actual.PathSpace.Group08.projection_marks
#print axioms SHEClosed.Actual.PathSpace.Group08.gaussian_of_control
#print axioms SHEClosed.Actual.PathSpace.Group08.stable_v8

