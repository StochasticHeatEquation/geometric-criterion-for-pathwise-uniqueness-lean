import Unified.Theory10.Causal

/-!
Stopped differences on a finite horizon. Space is the repository's
whole-plane L2 with zero extension. The comparison itself is in L2 of
(0,T) x D. No expected energy or moment of the data is required.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.Group16Stop
open Unified.Conv Unified.Couple.Lip Unified.Theory10
open scoped Unified.Conv

abbrev ScalarField (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ
abbrev Input (Ω : Type*) := ℝ≥0 → Ω → ℝ → Space
abbrev Source (Ω : Type*) := Ω → FiniteMeasure (ℝ≥0 × ℝ)
abbrev Start (Ω : Type*) := Ω → FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {D : Set ℝ}
    {b c u v : ScalarField Ω} {L C : ℝ} {σ : Ω → ℝ≥0}

def liftTime (σ : Ω → ℝ≥0) (ω : Ω) : WithTop ℝ≥0 := σ ω

def diffAt (σ : Ω → ℝ≥0) (u v : ScalarField Ω) : ScalarField Ω :=
  fun s ω y => if (s : WithTop ℝ≥0) ≤ liftTime σ ω then (u - v) s ω y else 0

structure FieldL2 (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (u : ScalarField Ω) : Prop where
  pred : PredictableField F u
  mem : ∀ᵐ ω ∂P, MemLp (slice u ω) 2 (Clock.spaceTime T)

structure InputL2 (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (G : Input Ω) : Prop where
  pred : Tail.Pred F G
  mem : ∀ᵐ ω ∂P, MemLp (slice G ω) 2 (Clock.spaceTime T)

theorem FieldL2.sub (hu : FieldL2 P F T u) (hv : FieldL2 P F T v) :
    FieldL2 P F T (u - v) := by
  refine ⟨sub_pred hu.pred hv.pred, ?_⟩
  filter_upwards [hu.mem, hv.mem] with ω h k
  exact h.sub k

theorem FieldL2.stopped (hu : FieldL2 P F T u) (hv : FieldL2 P F T v)
    (hs : IsStoppingTime F (liftTime σ)) : FieldL2 P F T (diffAt σ u v) := by
  have d := hu.sub hv
  have hp : PredictableField F (diffAt σ u v) := by
    -- Keep the paper's value at time zero. The integral convention
    -- stopField itself is supported on strictly positive input times.
    have he : diffAt σ u v = fun s ω y =>
        if 0 < s then stopField (liftTime σ) (u - v) s ω y else (u - v) s ω y := by
      funext s ω y
      by_cases h : 0 < s
      · rw [ite_eq_left h, diffAt, stopField]; split_ifs <;> grind
      · have h0 : s = 0 := le_antisymm (le_of_not_gt h) bot_le
        subst s
        have hz : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ liftTime σ ω :=
          WithTop.coe_le_coe.mpr bot_le
        rw [diffAt, ite_eq_left hz, ite_eq_right (lt_irrefl (0 : ℝ≥0))]
    rw [he]
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
      (Picard.predictable_time (F := F)).comp measurable_fst
    exact Measurable.ite (measurableSet_lt measurable_const ht) (d.pred.stopField hs) d.pred
  refine ⟨hp, ?_⟩
  filter_upwards [d.mem] with ω h
  refine h.mono (slice_meas (show Tail.Pred F (diffAt σ u v) from hp) ω).aestronglyMeasurable ?_
  filter_upwards with p
  simp only [slice, diffAt]
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem FieldL2.drive_input (hu : FieldL2 P F T u) (A : Heat)
    (hb : Multiplier F D b L) : InputL2 P F T (drive A T b u) := by
  have hp := drive_pred A hb hu.pred T
  refine ⟨hp, ?_⟩
  filter_upwards [hu.mem] with ω h
  refine h.of_le_mul (c := L * heatNorm T) (slice_meas hp ω).aestronglyMeasurable ?_
  filter_upwards with p
  have hn : 0 ≤ heatNorm T := Real.sqrt_nonneg _
  have hk := A.le p.2 (show (0 : ℝ≥0) ≤ p.1.toNNReal from bot_le)
    (show T ≤ 0 + T by simp)
  simp only [slice, drive]
  split
  · rw [norm_smul, norm_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hb.bound _ _ _) hk (norm_nonneg _) hb.nonneg) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg hb.nonneg hn) (norm_nonneg _)

def coord (x : Space) (G : Input Ω) : ScalarField Ω := fun s ω y => ⟪x, G s ω y⟫

theorem InputL2.coord_mem {G : Input Ω} (hg : InputL2 P F T G) (x : Space) :
    FieldL2 P F T (coord x G) := by
  refine ⟨hg.pred.comp (f := fun z => ⟪x,z⟫) (by fun_prop), ?_⟩
  filter_upwards [hg.mem] with ω h
  exact h.const_inner (𝕜 := ℝ) x

/- The interface is just the part of the finite-variance martingale
integral used here: linearity, commutation with a deterministic continuous
functional and the ordinary scalar stopping identity. Neither the heat
operator nor a support condition occurs in these laws. The variance bound
is unnecessary for this implication because all inputs have local L2. -/
structure Integral (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) where
  vector : Input Ω → ℝ≥0 → Ω → Space
  scalar : ScalarField Ω → ℝ≥0 → Ω → ℝ
  a : ℝ≥0
  variance : ∀ G, InputL2 P F T G →
    (∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≠ ∞ →
    (∫⁻ ω, ‖vector G T ω‖ₑ ^ 2 ∂P) ≤
      (a : ℝ≥0∞) * ∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P
  scalar_variance : ∀ g, FieldL2 P F T g →
    (∫⁻ ω, ∫⁻ p, ‖slice g ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P) ≠ ∞ →
    (∫⁻ ω, ‖scalar g T ω‖ₑ ^ 2 ∂P) ≤
      (a : ℝ≥0∞) * ∫⁻ ω, ∫⁻ p, ‖slice g ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P
  sub : ∀ G H, InputL2 P F T G → InputL2 P F T H →
    ∀ᵐ ω ∂P, vector (G - H) T ω = vector G T ω - vector H T ω
  test : ∀ G, InputL2 P F T G → ∀ x : Space,
    ∀ᵐ ω ∂P, ⟪x, vector G T ω⟫ = scalar (coord x G) T ω
  stop : ∀ g, FieldL2 P F T g → ∀ ρ : Ω → ℝ≥0,
    IsStoppingTime F (liftTime ρ) → (∀ ω, ρ ω ≤ T) →
    ∀ᵐ ω ∂P, scalar (stopField (liftTime ρ) g) T ω = scalar g (ρ ω) ω

omit m in
theorem drive_sub (A : Heat) (T : ℝ≥0) (b u v : ScalarField Ω) :
    drive A T b (u - v) = drive A T b u - drive A T b v := by
  funext s ω y
  simp only [drive, Pi.sub_apply]
  split <;> simp [mul_sub, sub_smul]

omit m in
theorem drive_coord_stop (A : Heat) (T : ℝ≥0) (b u v : ScalarField Ω)
    (σ : Ω → ℝ≥0) (x : Space) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ⟪x, drive A T b (diffAt σ u v) s ω y⟫ =
      if (s : WithTop ℝ≥0) ≤ liftTime σ ω then
        ⟪x, drive A T b u s ω y⟫ - ⟪x, drive A T b v s ω y⟫ else 0 := by
  by_cases hs : 0 < s
  · by_cases he : (s : WithTop ℝ≥0) ≤ liftTime σ ω
    · simp only [drive, diffAt, ite_eq_left hs, ite_eq_left he, Pi.sub_apply,
        mul_sub, sub_smul, inner_sub_right]
    · simp only [drive, diffAt, ite_eq_left hs, ite_eq_right he, mul_zero, zero_smul, inner_zero_right]
  · simp only [drive, ite_eq_right hs, inner_zero_right, sub_self, ite_self]

-- Stop the scalar read at r and at min(σ,r). No random operator is
-- commuted with the stochastic integral.
theorem projected (B : Integral P F T) (A : Heat) (hb : Multiplier F D b L)
    (hu : FieldL2 P F T u) (hv : FieldL2 P F T v)
    (hs : IsStoppingTime F (liftTime σ)) (r : ℝ≥0) (hr : r ≤ T) (x : Space) :
    ∀ᵐ ω ∂P, r ≤ σ ω →
      ⟪past r x, B.vector (drive A T b u) T ω⟫ -
      ⟪past r x, B.vector (drive A T b v) T ω⟫ =
      ⟪past r x, B.vector (drive A T b (diffAt σ u v)) T ω⟫ := by
  let g := coord (past r x) (drive A T b (u - v))
  let ρ := fun ω => min (σ ω) r
  have hρ : IsStoppingTime F (liftTime ρ) := by
    change IsStoppingTime F (fun ω => ((min (σ ω) r : ℝ≥0) : WithTop ℝ≥0))
    exact hs.min_const r
  have hg := (hu.sub hv).drive_input A hb
  have hw := (hu.stopped hv hs).drive_input A hb
  have hz (s : ℝ≥0) (ω : Ω) (y : ℝ) (h : r < s) : g s ω y = 0 :=
    past_drive A x b (u - v) T r s ω y h
  have hcut : stopField (liftTime (fun _ : Ω => r)) g = g := by
    funext s ω y
    by_cases h : r < s
    · rw [stopField, hz s ω y h, ite_self]
    by_cases hp : 0 < s
    · rw [stopField, liftTime, ite_eq_left (And.intro hp (WithTop.coe_le_coe.mpr (le_of_not_gt h)))]
    · simp [stopField, hp, g, coord, drive]
  have hboth : stopField (liftTime ρ) g =
      coord (past r x) (drive A T b (diffAt σ u v)) := by
    funext s ω y
    by_cases h : r < s
    · have hwz := past_drive A x b (diffAt σ u v) T r s ω y h
      simp only [stopField, hz s ω y h, ite_self, coord, hwz]
    have hsr : s ≤ r := le_of_not_gt h
    by_cases hp : 0 < s
    · simp only [stopField, liftTime, WithTop.coe_le_coe, hp, true_and, ρ, le_min_iff,
        and_iff_left hsr, g, coord, drive_coord_stop, drive_sub, Pi.sub_apply, inner_sub_right]
    · simp [stopField, hp, coord, drive]
  have hp : FieldL2 P F T g := hg.coord_mem _
  have h1 := B.stop g hp (fun _ => r) (isStoppingTime_const F r) (fun _ => hr)
  have h2 := B.stop g hp ρ hρ (fun _ => (min_le_right ..).trans hr)
  rw [hcut] at h1
  rw [hboth] at h2
  have hsub := B.sub _ _ (hu.drive_input A hb) (hv.drive_input A hb)
  rw [← drive_sub] at hsub
  filter_upwards [hsub, B.test _ hg (past r x), B.test _ hw (past r x), h1, h2]
    with ω he hd hw' ha hk hle
  have e : ρ ω = r := min_eq_right hle
  rw [← inner_sub_right, ← he, hd, hw', hk, e]
  exact ha

-- Convert the deterministic projected reads into one statement on the
-- random past. The last time slice is discarded only in space-time L2.
def OnPast (P : Measure Ω) (T : ℝ≥0) (σ : Ω → ℝ≥0) (X Y Z : Ω → Space) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
    p.1.toNNReal ≤ σ ω → X ω p - Y ω p = Z ω p

theorem rational_strip {X Y Z : Ω → Space} (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (h : ∀ r : ℝ≥0, r ≤ T → ∀ x : Space, ∀ᵐ ω ∂P, r ≤ σ ω →
      ⟪past r x, X ω⟫ - ⟪past r x, Y ω⟫ = ⟪past r x, Z ω⟫) :
    OnPast P T σ X Y Z := by
  have one (q : ℚ) :
      ∀ᵐ ω ∂P, (q : ℝ).toNNReal ≤ σ ω →
        ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≤ (q : ℝ) →
          X ω p - Y ω p = Z ω p := by
    let r := (q : ℝ).toNNReal
    by_cases hr : r ≤ T
    · have e := fixed_past (S := T) (τ := liftTime σ)
        (X := fun _ => X) (Y := fun _ => Y) (Z := fun _ => Z)
        (P := P) r (fun x => (h r hr x).mono fun ω hw hle =>
          hw (WithTop.coe_le_coe.mp hle))
      filter_upwards [e] with ω hw hle
      filter_upwards [hw (WithTop.coe_le_coe.mpr hle)] with p hp hq
      exact hp (hq.trans (Real.le_coe_toNNReal _))
    · exact hT.mono fun ω ht hle => (hr (hle.trans ht)).elim
  filter_upwards [ae_all_iff.mpr one] with ω hw
  have allq : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∀ q : ℚ,
      (q : ℝ).toNNReal ≤ σ ω → p.1 ≤ (q : ℝ) → X ω p - Y ω p = Z ω p := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : (q : ℝ).toNNReal ≤ σ ω
    · exact (hw q hq).mono fun p hp _ => hp
    · exact ae_of_all _ fun _ he => (hq he).elim
  have hn : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ (σ ω : ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ s : ℝ ∂volume, s ≠ (σ ω : ℝ) by simp [ae_iff])
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_of_ae allq, ae_restrict_of_ae hn] with p hp hne hle
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (lt_of_le_of_ne (Real.toNNReal_le_iff_le_coe.mp hle) hne)
  exact hp q (Real.toNNReal_le_iff_le_coe.mpr hq'.le) hq.le

-- Measure sources, including an atom at time zero. A.atom vanishes
-- before the emission and is uniformly bounded in the output Hilbert norm.
def initial (A : Heat) (T : ℝ≥0) (D : Set ℝ) (μ : FiniteMeasure ℝ) : Space :=
  ∫ y in D, A.atom T 0 y ∂μ.toMeasure

def source (A : Heat) (T : ℝ≥0) (D : Set ℝ) (R : FiniteMeasure (ℝ≥0 × ℝ)) : Space :=
  ∫ q in (univ : Set ℝ≥0) ×ˢ D, A.atom T q.1 q.2 ∂R.toMeasure

theorem source_read (A : Heat) (T t : ℝ≥0) (D : Set ℝ)
    (R : FiniteMeasure (ℝ≥0 × ℝ)) (x : Space) :
    ⟪past t x, source A T D R⟫ =
      ∫ q in Iic t ×ˢ D, ⟪past t x, A.atom T q.1 q.2⟫ ∂R.toMeasure := by
  let M := R.toMeasure.restrict ((univ : Set ℝ≥0) ×ˢ D)
  have hi : Integrable (fun q : ℝ≥0 × ℝ => A.atom T q.1 q.2) M :=
    (integrable_const (μ := M) (heatNorm T)).mono' (A.meas T).aestronglyMeasurable
      (ae_of_all _ fun q => A.le q.2 (show (0 : ℝ≥0) ≤ q.1 from bot_le)
        (show T ≤ 0 + T by simp))
  have hz (q : ℝ≥0 × ℝ) (hq : q ∉ Prod.fst ⁻¹' Iic t) :
      ⟪past t x, A.atom T q.1 q.2⟫ = 0 := by
    have ht : t < q.1 := lt_of_not_ge hq
    have he : past t (A.atom T q.1 q.2) = 0 := by
      apply Lp.ext
      filter_upwards [past_ae t (A.atom T q.1 q.2), A.late (S := T) q.2 ht,
        Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))] with p hp hk h0
      rw [hp, h0, Pi.zero_apply]
      by_cases hh : p ∈ (Prod.fst ⁻¹' Iic (t : ℝ) : Set (ℝ × ℝ))
      · rw [indicator_of_mem hh, hk hh]
      · exact indicator_of_notMem hh _
    rw [past_inner, he, inner_zero_right]
  change ⟪past t x, ∫ q, A.atom T q.1 q.2 ∂M⟫ = _
  rw [← integral_inner hi, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := M) (s := (Prod.fst ⁻¹' Iic t : Set (ℝ≥0 × ℝ)))
    (f := fun q : ℝ≥0 × ℝ => ⟪past t x, A.atom T q.1 q.2⟫) hz]
  have hM : M.restrict (Prod.fst ⁻¹' Iic t) = R.toMeasure.restrict (Iic t ×ˢ D) := by
    unfold M
    rw [Measure.restrict_restrict (measurable_fst measurableSet_Iic)]
    congr 1
    ext q
    simp
  rw [hM]

def SameSource (P : Measure Ω) (D : Set ℝ) (σ : Ω → ℝ≥0) (R R' : Source Ω) : Prop :=
  ∀ᵐ ω ∂P, (R ω).toMeasure.restrict (Iic (σ ω) ×ˢ D) =
    (R' ω).toMeasure.restrict (Iic (σ ω) ×ˢ D)

theorem source_past (A : Heat) (T : ℝ≥0) {R R' : Source Ω}
    (hs : SameSource P D σ R R') :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ σ ω →
      source A T D (R ω) p = source A T D (R' ω) p := by
  filter_upwards [hs] with ω h
  have eq : past (σ ω) (source A T D (R ω)) = past (σ ω) (source A T D (R' ω)) := by
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← past_inner,
      ← past_inner, source_read, source_read, h]
  have e := past_ae (σ ω) (source A T D (R ω))
  rw [eq] at e
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_of_ae e, ae_restrict_of_ae
    (past_ae (σ ω) (source A T D (R' ω)))] with p h1 h2 hp
  have hmem : p ∈ Prod.fst ⁻¹' Iic (σ ω : ℝ) := Real.toNNReal_le_iff_le_coe.mp hp
  rw [indicator_of_mem hmem] at h1 h2
  exact h1.symm.trans h2

-- For a symmetric semigroup the backward column at p=(t,x) is the
-- time reversal of the output column from (0,x) on horizon t. This
-- definition is independent of the Lp representative by preservation
-- of volume under reversal. It does not require c*u to be in L1.
def backward (A : Heat) (p q : ℝ × ℝ) : ℝ :=
  A.atom p.1.toNNReal 0 p.2 (p.1 - q.1, q.2)

theorem backward_mem (A : Heat) (p : ℝ × ℝ) :
    MemLp (backward A p) 2 (Clock.spaceTime p.1.toNNReal) := by
  have hr : MeasurePreserving (fun q : ℝ × ℝ => (p.1 - q.1, q.2)) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (volume.measurePreserving_sub_left p.1).prod (MeasurePreserving.id volume)
  have h := (Lp.memLp (A.atom p.1.toNNReal 0 p.2)).comp_measurePreserving hr
  rw [spaceTime_eq]
  exact h.mono_measure Measure.restrict_le_self

def drift (A : Heat) (c u : ScalarField Ω) (ω : Ω) (p : ℝ × ℝ) : ℝ :=
  ∫ q, backward A p q * (slice c ω q * slice u ω q) ∂Clock.spaceTime p.1.toNNReal

theorem drift_integrable (A : Heat) (hc : Multiplier F D c C)
    (hu : PredictableField F u) (ω : Ω) (hm : MemLp (slice u ω) 2 (Clock.spaceTime T))
    (p : ℝ × ℝ) (ht : p.1.toNNReal ≤ T) :
    Integrable (fun q => backward A p q * (slice c ω q * slice u ω q))
      (Clock.spaceTime p.1.toNNReal) := by
  have hle : Clock.spaceTime p.1.toNNReal ≤ Clock.spaceTime T := by
    rw [spaceTime_eq, spaceTime_eq]
    exact Measure.restrict_mono_set _ (fun _ h => ⟨h.1, h.2.trans (NNReal.coe_le_coe.mpr ht)⟩)
  have hcu : MemLp (fun q => slice c ω q * slice u ω q) 2 (Clock.spaceTime p.1.toNNReal) := by
    have hcm := slice_meas (show Tail.Pred F c from hc.pred) ω
    have hum := slice_meas (show Tail.Pred F u from hu) ω
    refine (hm.mono_measure hle).of_le_mul (c := C) (hcm.mul hum).aestronglyMeasurable ?_
    filter_upwards with q
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc.bound _ _ _) (norm_nonneg _)
  exact (backward_mem A p).integrable_mul hcu

theorem drift_past (A : Heat) (hc : Multiplier F D c C)
    (hu : PredictableField F u) (hv : PredictableField F v) (ω : Ω)
    (hm : MemLp (slice u ω) 2 (Clock.spaceTime T))
    (hn : MemLp (slice v ω) 2 (Clock.spaceTime T))
    (p : ℝ × ℝ) (ht : p.1.toNNReal ≤ T) (hs : p.1.toNNReal ≤ σ ω) :
    drift A c (diffAt σ u v) ω p = drift A c u ω p - drift A c v ω p := by
  unfold drift
  rw [← integral_sub (drift_integrable A hc hu ω hm p ht)
    (drift_integrable A hc hv ω hn p ht)]
  apply integral_congr_ae
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with q hq
  have h : 0 < q.1.toNNReal ∧ (q.1.toNNReal : WithTop ℝ≥0) ≤ liftTime σ ω :=
    ⟨Real.toNNReal_pos.mpr hq.1,
      WithTop.coe_le_coe.mpr ((Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hs)⟩
  simp only [slice, diffAt, ite_eq_left h.2, Pi.sub_apply, mul_sub]

-- M is the actual stochastic convolution at T in the output Hilbert space.
def value (A : Heat) (c u : ScalarField Ω) (M : Ω → Space) (ω : Ω) (p : ℝ × ℝ) : ℝ :=
  M ω p + drift A c u ω p

-- Equations are read only on the original open strip, including in
-- the killed case. Inputs to the integral use their zero extensions.
def strip (T : ℝ≥0) (D : Set ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict D)

theorem strip_le (T : ℝ≥0) (D : Set ℝ) : strip T D ≤ Clock.spaceTime T := by
  unfold strip Clock.spaceTime
  exact Measure.prod_mono (Measure.restrict_mono_set _
    (fun _ h => ⟨h.1, h.2.le⟩)) Measure.restrict_le_self

def Mild (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (D : Set ℝ) (A : Heat)
    (μ : Start Ω) (R : Source Ω) (c u : ScalarField Ω) (M : Ω → Space) : Prop :=
  FieldL2 P F T u ∧ ∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D,
    slice u ω p = initial A T D (μ ω) p + source A T D (R ω) p + value A c u M ω p

def masked (σ : Ω → ℝ≥0) (A : Heat) (c u : ScalarField Ω) (M : Ω → Space)
    (ω : Ω) (p : ℝ × ℝ) : ℝ :=
  if p.1.toNNReal ≤ σ ω then value A c u M ω p else 0

def Restricted (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (D : Set ℝ) (σ : Ω → ℝ≥0)
    (A : Heat) (c u v : ScalarField Ω) (Z : Ω → Space) : Prop :=
  FieldL2 P F T (diffAt σ u v) ∧
  ∀ᵐ ω ∂P, ∃ (hw : MemLp (slice (diffAt σ u v) ω) 2 (strip T D))
    (hk : MemLp (masked σ A c (diffAt σ u v) Z ω) 2 (strip T D)),
    hw.toLp _ = hk.toLp _

variable {μ : Start Ω} {R R' : Source Ω}

theorem assemble (A : Heat) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hR : SameSource P D σ R R')
    {X Y Z : Ω → Space} (hu : Mild P F T D A μ R c u X)
    (hv : Mild P F T D A μ R' c v Y) (he : OnPast P T σ X Y Z) :
    Restricted P F T D σ A c u v Z := by
  have hw := hu.1.stopped hv.1 hs
  refine ⟨hw, ?_⟩
  have htime : ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ T := by
    rw [spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    exact Real.toNNReal_le_iff_le_coe.mpr hp.2
  filter_upwards [hw.mem, hu.1.mem, hv.1.mem, hu.2, hv.2, source_past A T hR, he]
    with ω hm hmu hmv hx hy hr hz
  have hsle := ae_mono (strip_le T D)
  have eq : slice (diffAt σ u v) ω =ᵐ[strip T D] masked σ A c (diffAt σ u v) Z ω := by
    filter_upwards [htime.filter_mono hsle, hx, hy, hr.filter_mono hsle,
      hz.filter_mono hsle] with p ht h1 h2 h3 h4
    have e : slice (diffAt σ u v) ω p =
        if p.1.toNNReal ≤ σ ω then slice u ω p - slice v ω p else 0 := by
      simp only [slice, diffAt, liftTime, WithTop.coe_le_coe, Pi.sub_apply]
    rw [e, masked]
    by_cases hp : p.1.toNNReal ≤ σ ω
    · simp only [ite_eq_left hp, h1, h2, h3 hp, add_sub_add_left_eq_sub]
      unfold value
      rw [drift_past A hc hu.1.pred hv.1.pred ω hmu hmv p ht hp, ← h4 hp]
      ring
    · simp only [ite_eq_right hp]
  have hm' := hm.mono_measure (strip_le T D)
  exact ⟨hm', hm'.ae_eq eq, MemLp.toLp_congr _ _ eq⟩

/-- Finite-variance linear mild restriction with a common driver, both
multipliers, a finite random start and potentially different sources. -/
theorem linear_stop_restriction (B : Integral P F T) (A : Heat)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Mild P F T D A μ R c u (B.vector (drive A T b u) T))
    (hv : Mild P F T D A μ R' c v (B.vector (drive A T b v) T)) :
    Restricted P F T D σ A c u v (B.vector (drive A T b (diffAt σ u v)) T) :=
  assemble A hc hs hR hu hv (rational_strip hT (projected B A hb hu.1 hv.1 hs))

end Unified.Group16Stop

#check Unified.Group16Stop.linear_stop_restriction
#print axioms Unified.Group16Stop.linear_stop_restriction
