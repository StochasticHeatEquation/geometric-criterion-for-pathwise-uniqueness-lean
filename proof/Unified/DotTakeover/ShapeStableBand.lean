import Unified.DotTakeover.ShapeVectorChain
import Unified.Theory09.VectorActual
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeStableBand
open Unified.Theory09 Unified.Stable.Laplace

/-- A finite Poisson window with a.e. unit simple-time atoms is exactly a
finite sum of the unit Dirac masses at those actual sample points. -/
theorem finite_window_atoms (N : Measure Point) (hs : simpleTimes N)
    {A : Set Point} (_hA : MeasurableSet A) (hfin : N A ≠ ∞) :
    ∃ S : Finset Point, (∀ p ∈ S, p ∈ A ∧ N {p} = 1 ∧ N {q : Point | q.1 = p.1} ≤ 1) ∧
      N.restrict A = ∑ p ∈ S, Measure.dirac p := by
  classical
  let C := {p : Point | p ∈ A ∧ N {p} = 1 ∧ N {q : Point | q.1 = p.1} ≤ 1}
  have hEq : A =ᵐ[N] C := by
    filter_upwards [hs] with p hp
    exact ⟨fun h => ⟨h,hp⟩,fun h => h.1⟩
  have hC : C.Finite := by
    by_contra hInf
    let e := Set.Infinite.natEmbedding C hInf
    let f : ℕ → Point := fun i => (e i : Point)
    have hinj : Function.Injective f := fun i j he => e.injective (Subtype.ext he)
    have hf (i : ℕ) : f i ∈ C := (e i).property
    have hsub : (⋃ i, ({f i} : Set Point)) ⊆ A := by
      intro p hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      rw [mem_singleton_iff.mp hi]
      exact (hf i).1
    have hd : Pairwise (Function.onFun Disjoint (fun i : ℕ => ({f i} : Set Point))) := by
      intro i j hij
      exact disjoint_singleton.mpr (fun he => hij (hinj he))
    have he : N (⋃ i, ({f i} : Set Point)) = ∞ := by
      rw [measure_iUnion hd (fun _ => measurableSet_singleton _)]
      have hh (i : ℕ) : N ({f i} : Set Point) = 1 := (hf i).2.1
      simp_rw [hh]
      simp
    exact hfin (top_le_iff.mp (he ▸ measure_mono hsub))
  let S := hC.toFinset
  have hS (p : Point) (hp : p ∈ S) : p ∈ C := hC.mem_toFinset.mp hp
  refine ⟨S,hS,?_⟩
  rw [Measure.restrict_congr_set hEq]
  have he : C = ⋃ p ∈ S, ({p} : Set Point) := by
    ext p
    simp [S,hC.mem_toFinset]
  rw [he,Measure.restrict_biUnion_finset (fun p hp q hq hpq => disjoint_singleton.mpr hpq)
    (fun _ => measurableSet_singleton _)]
  rw [Measure.sum_fintype]
  have hE (p : ↑S) : N.restrict ({(p:Point)} : Set Point) = Measure.dirac (p : Point) := by
    rw [Measure.restrict_singleton,(hS p p.property).2.1,one_smul]
  simp_rw [hE]
  exact Finset.sum_attach _ _

theorem atoms_time_injective {S : Finset Point} {N : Measure Point}
    (hs : ∀ p ∈ S, N {p} = 1 ∧ N {q : Point | q.1 = p.1} ≤ 1) :
    Set.InjOn (fun p : Point => p.1) (↑S : Set Point) := by
  intro p hp q hq he
  by_contra hn
  have hsub : ({p} ∪ {q} : Set Point) ⊆ {r : Point | r.1 = p.1} := by
    intro r hr
    rcases hr with hr|hr
    · rw [mem_singleton_iff.mp hr]; rfl
    · rw [mem_singleton_iff.mp hr]; exact he.symm
  have h := measure_mono (μ := N) hsub
  rw [measure_union (disjoint_singleton.mpr hn) (measurableSet_singleton _),
    (hs p hp).1,(hs q hq).1] at h
  have hc := h.trans (hs p hp).2
  norm_num at hc

/-- The actual signed mark integral over a finite Poisson window is the sum
over its actual point set, for every measurable time restriction. -/
theorem finite_window_integral {N : Measure Point} {A : Set Point} (hA : MeasurableSet A)
    {S : Finset Point} (hS : N.restrict A = ∑ p ∈ S, Measure.dirac p)
    (f : Point → ℝ) (hf : ∀ p ∉ A, f p = 0) {T : Set Point} [DecidablePred (fun p : Point => p ∈ T)] (hT : MeasurableSet T) :
    ∫ p in T, f p ∂N = ∑ p ∈ S.filter (fun p => p ∈ T), f p := by
  classical
  rw [← integral_indicator hT]
  have he : T.indicator f = A.indicator (T.indicator f) := by
    funext p
    by_cases hp : p ∈ A
    · simp [hp]
    · simp [hp, hf p hp,Set.indicator_apply]
  rw [he,integral_indicator hA,hS]
  rw [integral_finsetSum_measure (fun p _ => integrable_dirac (by simp))]
  simp_rw [integral_dirac,Finset.sum_filter,Set.indicator_apply]


def pointTime (p : Point) : ℝ := p.1

noncomputable def atomTimes (S : Finset Point) : Finset ℝ := by
  classical
  exact S.image pointTime

noncomputable def jumpAt {ι : Type*} (S : Finset Point) (f : Point → ι → ℝ) (t : ℝ) : ι → ℝ := by
  classical
  exact ∑ p ∈ S.filter (fun p => pointTime p = t), f p

theorem atomTimes_sum_through {ι : Type*} (S : Finset Point) (f : Point → ι → ℝ) (t : ℝ) :
    ∑ s ∈ (atomTimes S).filter (fun s => s ≤ t), jumpAt S f s =
      ∑ p ∈ S.filter (fun p => pointTime p ≤ t), f p := by
  classical
  unfold jumpAt
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  ext p
  simp [atomTimes]
  intro hp ht
  exact ⟨p.1,p.2.1,p.2.2,hp,rfl⟩

theorem atomTimes_sum_before {ι : Type*} (S : Finset Point) (f : Point → ι → ℝ) (t : ℝ) :
    ∑ s ∈ (atomTimes S).filter (fun s => s < t), jumpAt S f s =
      ∑ p ∈ S.filter (fun p => pointTime p < t), f p := by
  classical
  unfold jumpAt
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  ext p
  simp [atomTimes]
  intro hp ht
  exact ⟨p.1,p.2.1,p.2.2,hp,rfl⟩

theorem jumpAt_atom {ι : Type*} (S : Finset Point) (f : Point → ι → ℝ)
    (hS : Set.InjOn (fun p : Point => p.1) (↑S : Set Point)) {p : Point} (hp : p ∈ S) :
    jumpAt S f (pointTime p) = f p := by
  classical
  unfold jumpAt
  have he : S.filter (fun q => pointTime q = pointTime p) = {p} := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · intro h
      exact hS h.1 hp (NNReal.coe_inj.mp h.2)
    · intro h
      subst q
      exact ⟨hp,rfl⟩
  rw [he,Finset.sum_singleton]

def signedMarkRate (a : Index) (f : Point → ℝ) (s : ℝ) :=
  ∫ q : ℝ × ℝ, f (s.toNNReal,q) ∂(volume.prod (marks a))

/-- The actual signed intensity integral, not just the exponential rate, is
the primitive of this time-local spatial and mark intensity. -/
theorem signed_rate_integral (a : Index) (f : Point → ℝ) (t : ℝ≥0)
    (hi : IntegrableOn f (before t) (intensity a)) :
    IntegrableOn (signedMarkRate a f) (Ioc (0:ℝ) t) ∧
      (∫ s in Ioc (0:ℝ) t, signedMarkRate a f s) = ∫ p in before t, f p ∂intensity a := by
  have ht : before t =ᵐ[intensity a] Ioc 0 t ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p hp
    have hpos : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
    simp [before,hpos]
  unfold IntegrableOn at *
  rw [Measure.restrict_congr_set ht,intensity,← Measure.restrict_prod_eq_prod_univ] at hi ⊢
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (t:ℝ) = Ioc 0 t := by ext; simp
  have hm : Measure.map NNReal.toReal
      (((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t)) =
      volume.restrict (Ioc (0:ℝ) (t:ℝ)) := by
    rw [← hpre,← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (t:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  rw [← hm,he.integrable_map_iff,he.integral_map,integral_prod _ hi]
  have h := hi.integral_prod_left
  simp only [Function.comp_def,signedMarkRate,Real.toNNReal_coe] at h ⊢
  exact ⟨h,trivial⟩


open Unified.DotTakeover.ShapeVectorChain

def poissonVectorDrift {ι : Type*} (a : Index) (heat : ℝ → ι → ℝ)
    (g : Point → ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => heat t i - signedMarkRate a (fun p => g p i) t

def poissonVector {ι : Type*} (a : Index) (N : Measure Point) (v : ι → ℝ)
    (heat : ℝ → ι → ℝ) (g : Point → ι → ℝ) (t : ℝ≥0) : ι → ℝ :=
  fun i => v i + (∫ r in (0:ℝ)..(t:ℝ), heat r i) + raw a N (fun p => g p i) t

def poissonVectorLeft {ι : Type*} (a : Index) (N : Measure Point) (v : ι → ℝ)
    (heat : ℝ → ι → ℝ) (g : Point → ι → ℝ) (t : ℝ≥0) : ι → ℝ :=
  fun i => v i + (∫ r in (0:ℝ)..(t:ℝ), heat r i) + rawPast a N (fun p => g p i) t

theorem signedMarkRate_interval {a : Index} {f : Point → ℝ} (t : ℝ≥0)
    (hi : Integrable f (intensity a)) :
    IntervalIntegrable (signedMarkRate a f) volume 0 (t:ℝ) ∧
    (∫ s in (0:ℝ)..(t:ℝ), signedMarkRate a f s) = throughTime (intensity a) f t := by
  obtain ⟨hI,hE⟩ := signed_rate_integral a f t hi.integrableOn
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg t)).mpr hI,?_⟩
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  exact hE

theorem poisson_vector_path_eq {ι : Type*} [Fintype ι] (a : Index) (N : Measure Point)
    (v : ι → ℝ) (heat : ℝ → ι → ℝ) (g : Point → ι → ℝ)
    {A : Set Point} (hA : MeasurableSet A) {S : Finset Point}
    (hS : N.restrict A = ∑ p ∈ S, Measure.dirac p) (hg : ∀ p ∉ A, ∀ i, g p i = 0)
    (hI : ∀ i, Integrable (fun p => g p i) (intensity a))
    (t : ℝ≥0) (hh : ∀ i, IntervalIntegrable (fun r => heat r i) volume 0 (t:ℝ)) :
    poissonVector a N v heat g t =
      finiteJumpPath 0 v (poissonVectorDrift a heat g) (atomTimes S) (jumpAt S g) t ∧
    poissonVectorLeft a N v heat g t =
      finiteJumpLeft 0 v (poissonVectorDrift a heat g) (atomTimes S) (jumpAt S g) t := by
  classical
  constructor
  · funext i
    obtain ⟨hi,he⟩ := signedMarkRate_interval t (hI i)
    have hAtoms := finite_window_integral hA hS (fun p => g p i) (fun p hp => hg p hp i) (before_meas t)
    have hSum := congrArg (fun f : ι → ℝ => f i) (atomTimes_sum_through S g t)
    simp only [Finset.sum_apply] at hSum
    change (∫ p in before t, g p i ∂N) = ∑ p ∈ S.filter (fun p => pointTime p ≤ (t:ℝ)), g p i at hAtoms
    unfold poissonVector finiteJumpPath driftCurve poissonVectorDrift raw
    rw [Pi.add_apply,Finset.sum_apply,intervalIntegral.integral_sub (hh i) hi,he,hSum,← hAtoms]
    unfold throughTime before
    ring
  · funext i
    obtain ⟨hi,he⟩ := signedMarkRate_interval t (hI i)
    have hAtoms := finite_window_integral hA hS (fun p => g p i) (fun p hp => hg p hp i)
      (T := {p : Point | p.1 < t}) (measurableSet_lt measurable_fst measurable_const)
    have hSum := congrArg (fun f : ι → ℝ => f i) (atomTimes_sum_before S g t)
    simp only [Finset.sum_apply] at hSum
    change (∫ p in {p : Point | p.1 < t}, g p i ∂N) = ∑ p ∈ S.filter (fun p => pointTime p < (t:ℝ)), g p i at hAtoms
    unfold poissonVectorLeft finiteJumpLeft driftCurve poissonVectorDrift rawPast
    rw [Pi.add_apply,Finset.sum_apply,intervalIntegral.integral_sub (hh i) hi,he,hSum,← hAtoms,through_intensity (hI i)]
    unfold earlier
    ring

theorem finiteJump_at_time {ι : Type*} (a : ℝ) (v : ι → ℝ) (d : ℝ → ι → ℝ)
    (S : Finset ℝ) (J : ℝ → ι → ℝ) {t : ℝ} (ht : t ∈ S) :
    finiteJumpPath a v d S J t = finiteJumpLeft a v d S J t+J t := by
  classical
  have he : S.filter (fun s => s ≤ t) = insert t (S.filter (fun s => s < t)) := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hs,hst⟩
      rcases hst.eq_or_lt with h|h
      · exact Or.inl h
      · exact Or.inr ⟨hs,h⟩
    · rintro (rfl|⟨hs,hst⟩)
      · exact ⟨ht,le_rfl⟩
      · exact ⟨hs,hst.le⟩
  unfold finiteJumpPath finiteJumpLeft
  rw [he,Finset.sum_insert (by simp)]
  abel

theorem atom_time_jump {ι : Type*} [Fintype ι] (a : Index) (N : Measure Point)
    (v : ι → ℝ) (heat : ℝ → ι → ℝ) (g : Point → ι → ℝ)
    {A : Set Point} (hA : MeasurableSet A) {S : Finset Point}
    (hS : N.restrict A = ∑ p ∈ S, Measure.dirac p)
    (htime : Set.InjOn (fun p : Point => p.1) (↑S : Set Point))
    (hg : ∀ p ∉ A, ∀ i, g p i = 0) (hI : ∀ i, Integrable (fun p => g p i) (intensity a))
    (p : Point) (hp : p ∈ S) (hh : ∀ i, IntervalIntegrable (fun r => heat r i) volume 0 (p.1:ℝ)) :
    poissonVector a N v heat g p.1 =
      poissonVectorLeft a N v heat g p.1+g p := by
  classical
  obtain ⟨hR,hL⟩ := poisson_vector_path_eq a N v heat g hA hS hg hI p.1 hh
  have ht : pointTime p ∈ atomTimes S := Finset.mem_image.mpr ⟨p,hp,rfl⟩
  rw [hR,hL]
  change finiteJumpPath 0 v (poissonVectorDrift a heat g) (atomTimes S) (jumpAt S g) (pointTime p) =
    finiteJumpLeft 0 v (poissonVectorDrift a heat g) (atomTimes S) (jumpAt S g) (pointTime p)+g p
  rw [finiteJump_at_time _ _ _ _ _ ht,jumpAt_atom S g htime hp]


/-- Genuine nonlinear finite mark-window formula for the physical compensated
Poisson vector, with the actual signed intensity drift. No assumption of
an Itô formula enters this theorem. -/
theorem poisson_finite_window_chain {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ} {M : ℝ}
    (hφ : BoundedDerivatives φ M) (a : Index) (N : Measure Point)
    (v : ι → ℝ) (heat : ℝ → ι → ℝ) (g : Point → ι → ℝ) (T : ℝ≥0)
    {A : Set Point} (hA : MeasurableSet A) {S : Finset Point}
    (hS : N.restrict A = ∑ p ∈ S, Measure.dirac p)
    (htime : Set.InjOn (fun p : Point => p.1) (↑S : Set Point))
    (hT : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ T)
    (hg : ∀ p ∉ A, ∀ i, g p i = 0)
    (hI : ∀ i, Integrable (fun p => g p i) (intensity a))
    (hh : ∀ i, IntervalIntegrable (fun r => heat r i) volume 0 (T:ℝ)) :
    let Y := poissonVector a N v heat g
    let L := poissonVectorLeft a N v heat g
    let dr := poissonVectorDrift a heat g
    let integrand := fun s : ℝ => fderiv ℝ φ (L s.toNNReal) (dr s)
    let jump := fun p : Point => φ (L p.1+g p)-φ (L p.1)
    IntervalIntegrable integrand volume 0 (T:ℝ) ∧
    (∫ s in (0:ℝ)..(T:ℝ), integrand s)+(∫ p in before T, jump p ∂N) = φ (Y T)-φ v := by
  classical
  intro Y L dr integrand jump
  have hD (i : ι) : IntervalIntegrable (fun r => dr r i) volume 0 (T:ℝ) :=
    (hh i).sub (signedMarkRate_interval T (hI i)).1
  have hTimes : ∀ s ∈ atomTimes S, s ∈ Ioc (0:ℝ) (T:ℝ) := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨mod_cast (hT p hp).1,mod_cast (hT p hp).2⟩
  have hh' (t : ℝ≥0) (ht : t ≤ T) (i : ι) : IntervalIntegrable (fun r => heat r i) volume 0 (t:ℝ) :=
    (hh i).mono (by rw [uIcc_of_le (NNReal.coe_nonneg _),uIcc_of_le (NNReal.coe_nonneg _)]; exact Icc_subset_Icc le_rfl (by exact_mod_cast ht)) le_rfl
  have hLeft (t : ℝ≥0) (ht : t ≤ T) :
      L t = finiteJumpLeft 0 v dr (atomTimes S) (jumpAt S g) t :=
    (poisson_vector_path_eq a N v heat g hA hS hg hI t (hh' t ht)).2
  have hRight (t : ℝ≥0) (ht : t ≤ T) :
      Y t = finiteJumpPath 0 v dr (atomTimes S) (jumpAt S g) t :=
    (poisson_vector_path_eq a N v heat g hA hS hg hI t (hh' t ht)).1
  have hinj : Set.InjOn pointTime (↑S : Set Point) := fun p hp q hq he => htime hp hq (NNReal.coe_inj.mp he)
  have hJump : (∑ s ∈ atomTimes S, jumpChange φ 0 v dr (atomTimes S) (jumpAt S g) s) =
      ∫ p in before T, jump p ∂N := by
    rw [finite_window_integral hA hS jump (fun p hp => by
      have he : g p = 0 := funext (hg p hp)
      simp [jump,he]) (before_meas T)]
    have he : S.filter (fun p => p ∈ before T) = S := by
      apply Finset.filter_true_of_mem
      intro p hp
      exact (hT p hp).2
    rw [he]
    unfold atomTimes
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hp
    have ht := (hT p hp).2
    have hc := atom_time_jump a N v heat g hA hS htime hg hI p hp (hh' _ ht)
    change φ (finiteJumpPath 0 v dr (atomTimes S) (jumpAt S g) p.1)-
      φ (finiteJumpLeft 0 v dr (atomTimes S) (jumpAt S g) p.1) = φ (L p.1+g p)-φ (L p.1)
    rw [← hRight p.1 ht,← hLeft p.1 ht]
    exact congrArg (fun w => φ w-φ (L p.1)) hc
  let F := fun s => fderiv ℝ φ (finiteJumpLeft 0 v dr (atomTimes S) (jumpAt S g) s) (dr s)
  obtain ⟨hFin,hEq⟩ := finite_jump_chain hφ v dr (atomTimes S) (jumpAt S g)
    (NNReal.coe_nonneg T) hTimes hD
  have he : F =ᵐ[volume.restrict (uIoc 0 (T:ℝ))] integrand := by
    rw [uIoc_of_le (NNReal.coe_nonneg T)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    unfold F integrand
    have ht : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [hLeft s.toNNReal ht,Real.coe_toNNReal _ hs.1.le]
  refine ⟨hFin.congr_ae he,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict he,← hJump,hRight T le_rfl]
  exact hEq


theorem clipped_heat_integral (θ t : ℝ≥0) {f : ℝ → ℝ}
    (hf : Integrable f (heatWindow θ)) :
    IntervalIntegrable ((Iic (θ:ℝ)).indicator f) volume 0 (t:ℝ) ∧
    (∫ r in (0:ℝ)..(t:ℝ), (Iic (θ:ℝ)).indicator f r) =
      ∫ r in Ioc (0:ℝ) ((min θ t : ℝ≥0):ℝ), f r := by
  refine ⟨?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg t)]
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Iic]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Iic]
    refine hf.mono_measure (Measure.restrict_mono ?_ le_rfl)
    intro r hr
    exact ⟨hr.2.1,hr.1⟩
  · rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t),setIntegral_indicator measurableSet_Iic,
      Set.Ioc_inter_Iic]
    congr 1
    simp [inf_comm]

def bandHeat {Ω : Type*} {ι : Type*} (X : Paths.Process Ω) (θ : Ω → ℝ≥0)
    (b : ι → ℝ → ℝ) (ω : Ω) (s : ℝ) (i : ι) :=
  (Iic (θ ω : ℝ)).indicator (halfDrift X (b i) ω) s

theorem bandProjection_poissonVector {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}
    {ι : Type*} (b : ι → ℝ → ℝ) (n : ℕ) (ω : Ω)
    (hHeat : ∀ i, Integrable (halfDrift X (b i) ω) (heatWindow (θ ω))) (t : ℝ≥0) :
    (fun i => bandProjection D μ X θ γ u (b i) n t ω) =
      poissonVector a (D.N ω) (fun i => Gaussian.pair μ (b i)) (bandHeat X θ b ω)
        (fun p => markBand a θ γ u b n (ω,p)) t ∧
    (fun i => bandRead D μ X θ γ u (b i) n ω t) =
      poissonVectorLeft a (D.N ω) (fun i => Gaussian.pair μ (b i)) (bandHeat X θ b ω)
        (fun p => markBand a θ γ u b n (ω,p)) t := by
  constructor
  · funext i
    have h := (clipped_heat_integral (θ ω) t (hHeat i)).2
    unfold bandProjection projectionBase poissonVector bandHeat
    rw [h]
    unfold halfDrift
    rw [integral_const_mul]
    rfl
  · funext i
    have h := (clipped_heat_integral (θ ω) t (hHeat i)).2
    unfold bandRead mixedPast poissonVectorLeft bandHeat
    rw [h,prefix_heat_window]
    rfl

/-- Genuine samplewise nonlinear Itô formula for the actual clipped stable
finite-band projections from Theory09, not a hypothetical finite atom path.
The common random stopping horizon θ is retained exactly. -/
theorem stable_band_nonlinear_path {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}
    {ι : Type*} [Fintype ι] {b : ι → ℝ → ℝ}
    (S : LocalSolution D γ μ X u) (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (ht : ∀ ω, θ ω ≤ T) (hb : ∀ i, Gaussian.IsTest (b i)) (n : ℕ)
    {φ : (ι → ℝ) → ℝ} {M : ℝ} (hφ : BoundedDerivatives φ M) :
    ∀ᵐ ω ∂P,
      let v := fun i => Gaussian.pair μ (b i)
      let Y := fun t i => bandProjection D μ X θ γ u (b i) n t ω
      let L := fun t i => bandRead D μ X θ γ u (b i) n ω t
      let g := fun p => markBand a θ γ u b n (ω,p)
      let dr := poissonVectorDrift a (bandHeat X θ b ω) g
      let integrand := fun s : ℝ => fderiv ℝ φ (L s.toNNReal) (dr s)
      let jump := fun p : Point => φ (L p.1+g p)-φ (L p.1)
      IntervalIntegrable integrand volume 0 (T:ℝ) ∧
      (∫ s in (0:ℝ)..(T:ℝ), integrand s)+(∫ p in before T, jump p ∂D.N ω) = φ (Y T)-φ v := by
  classical
  have hSimple (i : ι) := bandTest_simple S hθ (hb i) n
  choose A hA using fun i => (hSimple i).support
  let U := ⋃ i, (A i).carrier
  have hUm : MeasurableSet U := MeasurableSet.iUnion (fun i => (A i).measurable)
  have hUfin : intensity a U ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_iUnion_le (fun i => (A i).carrier))
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun i _ => (A i).finite
  let V : Window a := ⟨U ∩ before T,hUm.inter (before_meas T),
    ne_top_of_le_ne_top hUfin (measure_mono inter_subset_left)⟩
  have hzero := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const) (time_fibre_null a 0)
  have hSections : ∀ᵐ ω ∂P, ∀ i, Integrable (fun p => bandTest a θ γ u (b i) n (ω,p)) (intensity a) :=
    ae_all_iff.mpr fun i => (band_sections D (hSimple i)).mono fun _ hs => hs.2
  have hHeat : ∀ᵐ ω ∂P, ∀ i, Integrable (halfDrift X (b i) ω) (heatWindow (θ ω)) := by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨_,_,_,heq⟩ := S.equation _ (hb i)
    filter_upwards [heq] with ω hw
    exact (hw (θ ω)).2.2.1.integrable.const_mul _
  have hVfin : ∀ᵐ ω ∂P, (D.N ω) V.carrier ≠ ∞ := (D.version V).mono fun _ h => h ▸ ENNReal.natCast_ne_top _
  filter_upwards [sample_simple D, hVfin,hzero,hSections,hHeat] with ω hs hV hz hI hH
  obtain ⟨K,hK,hKmeasure⟩ := finite_window_atoms (D.N ω) hs V.measurable hV
  have htime := atoms_time_injective (fun p hp => (hK p hp).2)
  have hT' (p : Point) (hp : p ∈ K) : 0 < p.1 ∧ p.1 ≤ T := by
    obtain ⟨hVp,hu,_⟩ := hK p hp
    have ht' : p.1 ≤ T := hVp.2
    refine ⟨?_,ht'⟩
    by_contra! he
    have he' : p.1 = 0 := le_antisymm he bot_le
    have hsub : {p} ⊆ {q : Point | q.1 = 0} := singleton_subset_iff.mpr he'
    have h := measure_mono (μ := D.N ω) hsub
    rw [hu,hz] at h
    norm_num at h
  let g := fun p => markBand a θ γ u b n (ω,p)
  have hg (p : Point) (hp : p ∉ V.carrier) (i : ι) : g p i = 0 := by
    by_cases hu : p ∈ U
    · have htp : T < p.1 := lt_of_not_ge (fun h => hp ⟨hu,h⟩)
      exact closedBand_cut ht a (fun z => markField γ u (b i) z.1 z.2) n ω p htp
    · exact hA i (ω,p) (fun h => hu (mem_iUnion.mpr ⟨i,h⟩))
  let heat := bandHeat X θ b ω
  let v := fun i => Gaussian.pair μ (b i)
  have hh (i : ι) : IntervalIntegrable (fun r => heat r i) volume 0 (T:ℝ) :=
    (clipped_heat_integral (θ ω) T (hH i)).1
  have hh' := poisson_finite_window_chain hφ a (D.N ω) v heat g T V.measurable hKmeasure htime hT' hg hI hh
  have hY (t : ℝ≥0) := (bandProjection_poissonVector (D := D) (μ := μ) (u := u) (γ := γ) b n ω hH t).1
  have hL (t : ℝ≥0) := (bandProjection_poissonVector (D := D) (μ := μ) (u := u) (γ := γ) b n ω hH t).2
  have hL' (t : ℝ≥0) : poissonVectorLeft a (D.N ω) v heat g t =
      fun i => bandRead D μ X θ γ u (b i) n ω t := (hL t).symm
  have hY' (t : ℝ≥0) : poissonVector a (D.N ω) v heat g t =
      fun i => bandProjection D μ X θ γ u (b i) n t ω := (hY t).symm
  change IntervalIntegrable (fun s : ℝ => fderiv ℝ φ (poissonVectorLeft a (D.N ω) v heat g s.toNNReal)
    (poissonVectorDrift a heat g s)) volume 0 (T:ℝ) ∧
    (∫ s in (0:ℝ)..(T:ℝ), fderiv ℝ φ (poissonVectorLeft a (D.N ω) v heat g s.toNNReal)
      (poissonVectorDrift a heat g s)) + (∫ p in before T, φ (poissonVectorLeft a (D.N ω) v heat g p.1+g p)-
      φ (poissonVectorLeft a (D.N ω) v heat g p.1) ∂D.N ω) = φ (poissonVector a (D.N ω) v heat g T)-φ v at hh'
  simp_rw [hL',hY'] at hh'
  exact hh'

#print axioms stable_band_nonlinear_path

#print axioms poisson_finite_window_chain

#print axioms signedMarkRate_interval
#print axioms poisson_vector_path_eq
#print axioms finiteJump_at_time
#print axioms atom_time_jump

#print axioms atomTimes_sum_through
#print axioms atomTimes_sum_before
#print axioms jumpAt_atom
#print axioms signed_rate_integral

#print axioms finite_window_atoms
#print axioms atoms_time_injective
#print axioms finite_window_integral
end Unified.DotTakeover.ShapeStableBand
