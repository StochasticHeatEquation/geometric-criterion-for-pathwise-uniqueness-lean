import Unified.Theory10.Occupation
import Unified.Theory10.Full
import Unified.ConvStable
import Unified.ConvObservation

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv

/-- The output restriction is an orthogonal projection. Only consistency
of the atom as the OUTPUT horizon varies is used here. -/
def RestrictsHeat
    (A : Heat) : Prop :=
  ∀ {S T : ℝ≥0}, S ≤ T → ∀ s y, past S (A.atom T s y) = A.atom S s y

theorem restricts_heat_of_kernel
    (A : Heat) (k : ℝ≥0 → ℝ → ℝ × ℝ → ℝ)
    (ha : ∀ T s y, ⇑(A.atom T s y) =ᵐ[volume] fun p =>
      if (s:ℝ) < p.1 ∧ p.1 < (T:ℝ) then k s y p else 0) :
    RestrictsHeat A := by
  intro S T hS s y
  have hn : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ (S:ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (S:ℝ)
      by rw [ae_iff]; simp)
  apply Lp.ext
  filter_upwards [past_ae S (A.atom T s y),ha T s y,ha S s y,hn] with p hp ht hs he
  rw [hp,hs]
  by_cases h : p ∈ (Prod.fst ⁻¹' Iic (S:ℝ) : Set (ℝ × ℝ))
  · have h' : p.1 < (S:ℝ) := lt_of_le_of_ne h he
    rw [indicator_of_mem h,ht]
    simp only [h',h'.trans_le (NNReal.coe_le_coe.mpr hS),and_true]
  have h' : ¬ p.1 < (S:ℝ) := fun e => h e.le
  rw [indicator_of_notMem h,if_neg (fun hc => h' hc.2)]

theorem free_heat_restricts
    : RestrictsHeat freeHeat := by
  exact restricts_heat_of_kernel freeHeat
    (fun s y p => heatKernel (p.1 - (s:ℝ)) (y - p.2)) Conv.atom_ae

theorem window_heat_restricts
    (V : Unified.Theory10.Window) (W : Measure Traj) [IsProbabilityMeasure W]
    (bm : IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) W) :
    RestrictsHeat (V.pathDensity W bm).heat := by
  refine restricts_heat_of_kernel _ (fun s y p =>
    V.density W (Unified.Theory10.Window.lag (s,y) p.1) p.2) ?_
  intro T s y
  exact ((V.pathDensity W bm).square T (s,y)).coeFn_toLp

theorem restrict_drive_inner
    {Ω : Type*} {A : Heat} (hA : RestrictsHeat A)
    {S T : ℝ≥0} (hS : S ≤ T) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (x : Space) (s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ⟪past S x,drive A T c u s ω y⟫ = ⟪x,drive A S c u s ω y⟫ := by
  by_cases ht : 0 < s
  · simp only [drive,if_pos ht,real_inner_smul_right,past_inner,hA hS]
  simp only [drive,if_neg ht,inner_zero_right]

/-- A compensated integral supported in the shorter time interval has
the same value at the two deterministic terminal times. -/
theorem compensated_prefix_value
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {S T : ℝ≥0} (hS : S ≤ T)
    {g : Ω × Point → ℝ} {J : ℝ≥0 → Ω → ℝ} (hj : Compensated D g J)
    (hg : ∀ z : Ω × Point, S < z.2.1 → g z = 0) :
    ∀ᵐ ω ∂P, J T ω = J S ω := by
  have ha : (futureSet S univ).indicator g = 0 := by
    funext z
    by_cases h : z ∈ futureSet S univ
    · exact (indicator_of_mem h g).trans (hg z h.1)
    exact indicator_of_notMem h g
  have h := hj.after S
  rw [ha] at h
  filter_upwards [h.unique (Compensated.zero D)] with ω hw
  simpa only [min_eq_left hS,Pi.zero_apply,sub_eq_zero] using hw T

/-- The jump integral is restricted on its output coordinate. There is
no change of probability space and no conditioning of the integrand. -/
theorem jump_prefix
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U V : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) (hv : MeasurableSet V)
    {A : Heat} (hA : RestrictsHeat A) {S T : ℝ≥0} (hS : S ≤ T)
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    (hp : PredictableField F u) (hf : Square P T univ u)
    {X : ℝ≥0 → Ω → Space} (hx : Jump Conv.basis D (drive A T c u) 0 T (bandSet U V) X) :
    ∃ Y, Jump Conv.basis D (drive A S c u) 0 S (bandSet U V) Y ∧
      ∀ᵐ ω ∂P, past S (X T ω) = Y S ω := by
  have hs : MeasurableSet (bandSet U V) := measurable_snd (hu.prod hv)
  obtain ⟨Y,hy⟩ := jump_exists Conv.basis D (drive_pred A hc hp S) hs
    (jump_clock hu hb a (drive_supp A hc S u) (drive_mem hu A hc hp hf hS))
  refine ⟨Y,hy,?_⟩
  have coord (x : Space) : ∀ᵐ ω ∂P, ⟪past S x,X T ω⟫ = ⟪x,Y S ω⟫ := by
    have hi := hx.scalarize (drive_pred A hc hp T) hs
      (jump_clock hu hb a (drive_supp A hc T u) (drive_mem hu A hc hp hf le_rfl)) (past S x)
    have hj := hy.scalarize (drive_pred A hc hp S) hs
      (jump_clock hu hb a (drive_supp A hc S u) (drive_mem hu A hc hp hf hS)) x
    have eq : markedSlice (fun ω t y => ⟪past S x,drive A T c u t ω y⟫) 0 T (bandSet U V) =
        markedSlice (fun ω t y => ⟪x,drive A S c u t ω y⟫) 0 S (bandSet U V) := by
      funext z
      unfold markedSlice
      by_cases h : z.2 ∈ bandSet U V ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) S
      · have ht : z.2 ∈ bandSet U V ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T :=
          ⟨h.1,h.2.1,h.2.2.trans hS⟩
        rw [indicator_of_mem ht,indicator_of_mem h]
        exact congrArg (· * max z.2.2.2 0) (restrict_drive_inner hA hS c u x z.2.1 z.1 z.2.2.1)
      rw [indicator_of_notMem h]
      by_cases ht : z.2 ∈ bandSet U V ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
      · have hlt : S < z.2.1 := lt_of_not_ge (fun e => h ⟨ht.1,ht.2.1,e⟩)
        rw [indicator_of_mem ht]
        exact (congrArg (· * max z.2.2.2 0)
          (past_drive A x c u T S z.2.1 z.1 z.2.2.1 hlt)).trans (zero_mul _)
      exact indicator_of_notMem ht _
    rw [eq] at hi
    have freeze := compensated_prefix_value hS hj (by
      intro z hz
      exact indicator_of_notMem
        (show z.2 ∉ bandSet U V ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) S from
          fun h => (not_le.mpr hz) h.2.2) _)
    filter_upwards [hi.unique hj,freeze] with ω h1 h2 using (h1 T).trans h2
  filter_upwards [ae_all_iff.mpr fun i => coord (Conv.basis i)] with ω h
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← past_inner,h i]

theorem drift_prefix
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (a : Index) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {A : Heat}
    (hA : RestrictsHeat A) {S T : ℝ≥0} (hS : S ≤ T)
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    (hp : PredictableField F u) (hf : Square P T univ u) (M : ℝ) :
    ∀ᵐ ω ∂P, past S (vectorDrift a T U M (drive A T c u) ω) =
      vectorDrift a S U M (drive A S c u) ω := by
  filter_upwards [drive_mem hu A hc hp hf hS,drive_mem hu A hc hp hf le_rfl] with ω hs ht
  have hshort : Integrable (vecTest (drive A S c u) ω)
      (timeSpace.restrict (Ioc 0 S ×ˢ U)) := by
    letI : IsFiniteMeasure (box S U) := finite_box hb S
    exact hs.integrable one_le_two
  have hlong : Integrable (vecTest (drive A T c u) ω)
      (timeSpace.restrict (Ioc 0 T ×ˢ U)) := by
    letI : IsFiniteMeasure (box T U) := finite_box hb T
    exact ht.integrable one_le_two
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← past_inner]
  simp only [vectorDrift,real_inner_smul_right,← integral_inner hlong,← integral_inner hshort]
  congr 1
  rw [← integral_indicator (measurableSet_Ioc.prod hu),
    ← integral_indicator (measurableSet_Ioc.prod hu)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ Ioc 0 S ×ˢ U
  · have ht' : p ∈ Ioc 0 T ×ˢ U := ⟨⟨h.1.1,h.1.2.trans hS⟩,h.2⟩
    rw [indicator_of_mem ht',indicator_of_mem h]
    exact restrict_drive_inner hA hS c u _ _ _ _
  rw [indicator_of_notMem h]
  by_cases ht' : p ∈ Ioc 0 T ×ˢ U
  · have hlt : S < p.1 := lt_of_not_ge (fun e => h ⟨⟨ht'.1.1,e⟩,ht'.2⟩)
    rw [indicator_of_mem ht']
    exact past_drive A _ c u T S _ _ _ hlt
  exact indicator_of_notMem ht' _

theorem prefix_representative
    {S : ℝ≥0} {X Y : Space} (he : past S X = Y) :
    ⇑X =ᵐ[Clock.spaceTime S] ⇑Y := by
  rw [Conv.spaceTime_eq,← he]
  filter_upwards [ae_restrict_of_ae (past_ae S X),
    ae_restrict_mem (measurable_fst measurableSet_Ioc)] with p hp ht
  exact ((hp.trans (indicator_of_mem (show p ∈ Prod.fst ⁻¹' Iic (S:ℝ) from ht.2) _))).symm

theorem prefix_measure_le
    {S T : ℝ≥0} (hS : S ≤ T) :
    Clock.spaceTime S ≤ Clock.spaceTime T := by
  rw [Conv.spaceTime_eq,Conv.spaceTime_eq]
  exact Measure.restrict_mono_set _ (preimage_mono
    (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hS)))

/-- Only the stochastic convolution on the given horizon is supplied. -/
def HorizonCap
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)
    (A : Heat) (T : ℝ≥0) (U : Set ℝ) (M : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  PredictableField F u ∧ Square P T univ u ∧
    ∃ X, Jump Conv.basis D (drive A T c u) 0 T (bandSet U (Ioc 0 M)) X ∧
      ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
        slice u ω p = G ω p + (X T ω - vectorDrift a T U M (drive A T c u) ω : Space) p

def HorizonFull
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)
    (A : Heat) (T : ℝ≥0) (U : Set ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  PredictableField F u ∧ Square P T univ u ∧
    ∃ X, Jump Conv.basis D (drive A T c u) 0 T (bandSet U (Ioi 0)) X ∧
      ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, slice u ω p = G ω p + X T ω p

theorem horizon_cap_iff
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {A : Heat} (hA : RestrictsHeat A) {T : ℝ≥0}
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {L M : ℝ} (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ} :
    HorizonCap D A T U M c u G ↔ Capped D A T U M c u G := by
  refine ⟨?_,fun h => ⟨h.1,h.2.1,h.2.2 T le_rfl⟩⟩
  rintro ⟨hp,hf,X,hx,he⟩
  refine ⟨hp,hf,?_⟩
  intro S hS
  obtain ⟨Y,hy,hj⟩ := jump_prefix D hu hb measurableSet_Ioc hA hS hc hp hf hx
  refine ⟨Y,hy,?_⟩
  filter_upwards [he,hj,drift_prefix a hu hb hA hS hc hp hf M] with ω hw hj' hd
  have e : past S (X T ω - vectorDrift a T U M (drive A T c u) ω) =
      Y S ω - vectorDrift a S U M (drive A S c u) ω := by
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← past_inner,
      inner_sub_right,inner_sub_right,past_inner,past_inner,hj',hd]
  filter_upwards [ae_mono (prefix_measure_le hS) hw,prefix_representative e]
    with p h1 h2
  exact h1.trans (congrArg (G ω p + ·) h2)

theorem horizon_full_iff
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {A : Heat} (hA : RestrictsHeat A) {T : ℝ≥0}
    {c u : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ} :
    HorizonFull D A T U c u G ↔ Full D A T U c u G := by
  refine ⟨?_,fun h => ⟨h.1,h.2.1,h.2.2 T le_rfl⟩⟩
  rintro ⟨hp,hf,X,hx,he⟩
  refine ⟨hp,hf,?_⟩
  intro S hS
  obtain ⟨Y,hy,hj⟩ := jump_prefix D hu hb measurableSet_Ioi hA hS hc hp hf hx
  refine ⟨Y,hy,?_⟩
  filter_upwards [he,hj] with ω hw hj'
  filter_upwards [ae_mono (prefix_measure_le hS) hw,prefix_representative hj']
    with p h1 h2
  exact h1.trans (congrArg (G ω p + ·) h2)

end SHEUnified.R2
