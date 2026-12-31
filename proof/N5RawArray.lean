import N4DriverLimit
import Group21.K2Fresh

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional SHEClosed.Joint
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem
open Group17.StableArray SHEClosed.Actual.Tight PathSpace TopologicalSpace
open SHEUnified.K2 SHEUnified.K2.FilteredPlane
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {k d : ℕ} {c : Side} (R : Raw P F k)

def rawWindow (A : NoiseSet) : Win :=
  ⟨A.carrier,A.measurable,by
    rw [planeArea,Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply A.measurable,
      ← Measure.volume_eq_prod]
    exact ne_top_of_le_ne_top A.finiteVolume (measure_mono inter_subset_left)⟩

def centered (A : NoiseSet) (ω : Ω) :=
  (R.count A.carrier ω : ℝ) - countRate k A.carrier

/-- The rate-2k² count array of the very same K2 input. -/
def rawArray (c : Side) (ω : Ω) (p : Sheet c) :=
  1 / (k:ℝ) * centered R (planeBox p) ω

lemma rawArray_toPlane [IsProbabilityMeasure P] [F.IsComplete P] (c : Side) (ω : Ω) (p : Sheet c) :
    rawArray R c ω p = 1 / (k:ℝ) *
      ((R.toPlane.count (planeBox p).carrier ω : ℝ) - countRate k (planeBox p).carrier) := rfl

theorem rawArray_version (c : Side) :
    ∀ᵐ ω ∂P, ∀ p : Sheet c, rawArray R c ω p = 1 / (k:ℝ) *
      ((R.N ω).real (planeBox p).carrier - countRate k (planeBox p).carrier) := by
  filter_upwards [ae_all_iff.mpr fun p : Sheet c => R.version (rawWindow (planeBox p))] with ω hw
  intro p
  have hh : R.N ω (planeBox p).carrier = (R.count (planeBox p).carrier ω : ℝ≥0∞) := hw p
  rw [rawArray,centered,measureReal_def,hh,ENNReal.toReal_natCast]

lemma raw_read (p : Sheet c)
    (h : Measurable[G] (R.count (planeBox p).carrier)) :
    Measurable[G] (fun ω => rawArray R c ω p) :=
  measurable_const.mul (((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp h).sub
    (measurable_const (a := (countRate k (planeBox p).carrier:ℝ))))

theorem rawArray_meas (c : Side) : Measurable (rawArray R c) :=
  Measurable.of_eval fun p => raw_read R p (R.measurable (rawWindow (planeBox p)))

lemma raw_past (r : ℚ) (hr : 0 ≤ r) :
    Measurable[F (r:ℝ).toNNReal] (rawArray R (.past r)) := by
  apply @Measurable.of_eval Ω (Sheet (.past r)) (fun _ => ℝ) (F (r:ℝ).toNNReal) _
  intro p
  apply raw_read
  apply R.past _ (rawWindow (planeBox p))
  intro z hz
  have h0 : 0 ≤ z.1 := (planeBox p).nonnegTime z hz
  have h : z.1.toNNReal ∈ Ioc (startQ p.1) (stopQ p.1) := by
    rw [mem_Ioc,← NNReal.coe_lt_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ h0]
    exact hz.1
  have hh : (z.1.toNNReal:ℝ) ≤ (r:ℝ) := p.2.2.2.2 h
  rw [Real.coe_toNNReal _ (by exact_mod_cast hr)]
  rwa [Real.coe_toNNReal _ h0] at hh

lemma raw_future (r : ℚ) (hr : 0 ≤ r) :
    Measurable[FilteredPlane.observations R.count (r:ℝ).toNNReal] (rawArray R (.future r)) := by
  apply @Measurable.of_eval Ω (Sheet (.future r)) (fun _ => ℝ)
    (FilteredPlane.observations R.count (r:ℝ).toNNReal) _
  intro p
  apply raw_read
  apply Measurable.of_comap_le
  refine le_iSup_of_le ⟨rawWindow (planeBox p),?_⟩ le_rfl
  intro z hz
  have h0 : 0 ≤ z.1 := (planeBox p).nonnegTime z hz
  have h : z.1.toNNReal ∈ Ioc (startQ p.1) (stopQ p.1) := by
    rw [mem_Ioc,← NNReal.coe_lt_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ h0]
    exact hz.1
  have hh : (r:ℝ) < (z.1.toNNReal:ℝ) := p.2.2.2.2 h
  rw [Real.coe_toNNReal _ (by exact_mod_cast hr)]
  rwa [Real.coe_toNNReal _ h0] at hh

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem raw_split (A : ι → NoiseSet) (ν : Measure Plane)
    (hf : ∀ s, ν (piece A s).carrier ≠ ∞) (i : ι) :
    ν.real (A i).carrier = ∑ s : ι → Bool,
      if s i then ν.real (piece A s).carrier else 0 := by
  refine split_size ν _ (disjoint_piece A) (fun s => (piece A s).measurable) hf _ _ ?_
  intro z
  constructor
  · intro hz
    obtain ⟨s,hs⟩ := has_piece A i hz
    exact ⟨s,(hs.2 i).mp hz,hs⟩
  rintro ⟨s,h,hs⟩
  exact (hs.2 i).mpr h

lemma countRate_eq (A : NoiseSet) :
    (countRate k A.carrier:ℝ) = 2*(k:ℝ)^2 * planeArea.real A.carrier := by
  simp [countRate,measureReal_def,ENNReal.coe_toNNReal_eq_toReal]

theorem centered_split (A : ι → NoiseSet) (i : ι) :
    ∀ᵐ ω ∂P, centered R (A i) ω =
      ∑ s : ι → Bool, if s i then centered R (piece A s) ω else 0 := by
  filter_upwards [R.version (rawWindow (A i)),
    ae_all_iff.mpr fun s => R.version (rawWindow (piece A s))] with ω h h'
  change R.N ω (A i).carrier = (R.count (A i).carrier ω : ℝ≥0∞) at h
  change ∀ s, R.N ω (piece A s).carrier = (R.count (piece A s).carrier ω : ℝ≥0∞) at h'
  have he := raw_split A (R.N ω) (fun s => by rw [h' s];simp) i
  simp only [measureReal_def,h,h',ENNReal.toReal_natCast] at he
  rw [centered,he,countRate_eq,raw_split A planeArea
    (fun s => (rawWindow (piece A s)).2.2) i,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by cases s i <;> simp [centered,countRate_eq]

theorem raw_linear_split (p : ι → Sheet c) (w : ι → ℝ) :
    (fun ω => ∑ i, w i * rawArray R c ω (p i)) =ᵐ[P]
      (fun ω => ∑ s : ι → Bool, weightSum w s * (1/(k:ℝ)) *
        centered R (piece (planeBox ∘ p) s) ω) := by
  filter_upwards [ae_all_iff.mpr (centered_split R (planeBox ∘ p))] with ω h
  have he (i) : rawArray R c ω (p i) =
      1/(k:ℝ) * centered R ((planeBox ∘ p) i) ω := rfl
  simp only [he,h,weightSum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    by cases s i <;> simp [mul_assoc]

omit [DecidableEq ι] in
lemma raw_disjoint (A : ι → NoiseSet)
    (ha : Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier)) :
    iIndepFun (fun i => R.count (A i).carrier) P := by
  let e := Fintype.equivFin ι
  have h := (R.disjoint _ (rawWindow ∘ A ∘ e.symm)
    (fun _ _ h => ha (e.symm.injective.ne h))).precomp e.injective
  simpa only [Function.comp_apply,e.symm_apply_apply,rawWindow] using h

theorem raw_atom_cf (A : NoiseSet) (ha : ∀ z ∈ A.carrier, 0 < z.1) (d t : ℝ) :
    charFun (P.map (fun ω => d * (1/(k:ℝ)) * centered R A ω)) t =
      expTerm d (volume.real A.carrier) t k := by
  have hs : A.carrier ⊆ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨ha z hz,mem_univ _⟩
  have hv : planeArea A.carrier = volume A.carrier := by
    rw [planeArea,Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply A.measurable,
      inter_eq_self_of_subset_left hs,Measure.volume_eq_prod]
  have he : (countRate k A.carrier:ℝ) = volume.real A.carrier * (2*(k:ℝ)^2) := by
    rw [countRate_eq,measureReal_def,measureReal_def,hv,mul_comm]
  have h := poisson_cf (r := countRate k A.carrier) (Y := R.count A.carrier) (R.measurable (rawWindow A)) (R.law (rawWindow A)) (d*(1/(k:ℝ))) t
  refine h.trans ?_
  unfold expTerm
  congr 1
  rw [he,show (((d * (1 / (k:ℝ)) * t:ℝ):ℂ) * Complex.I) =
        ((d*t:ℝ):ℂ) * Complex.I / k by push_cast; ring]
  push_cast
  ring

theorem raw_cf (p : ι → Sheet c) (w : ι → ℝ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ i, w i * rawArray R c ω (p i))) t =
      ∏ s : ι → Bool, expTerm (weightSum w s) (volume.real (piece (planeBox ∘ p) s).carrier) t k := by
  let A := piece (planeBox ∘ p)
  let g := fun s (n : ℕ) => weightSum w s * (1/(k:ℝ)) * ((n:ℝ) - countRate k (A s).carrier)
  let X := fun s => g s ∘ R.count (A s).carrier
  have hg (s) : Measurable (g s) := .of_discrete
  have hm (s) : AEMeasurable (X s) P := ((hg s).comp (R.measurable (rawWindow (A s)))).aemeasurable
  have hi : iIndepFun X P := (raw_disjoint R A (disjoint_piece _)).comp g hg
  let : IsProbabilityMeasure P := hi.isProbabilityMeasure
  rw [Measure.map_congr (raw_linear_split R p w)]
  change charFun (P.map (fun ω => ∑ s, X s ω)) t = _
  rw [hi.charFun_map_fun_sum_eq_prod hm,Finset.prod_apply]
  refine Finset.prod_congr rfl fun s _ => raw_atom_cf R (A s) ?_ (weightSum w s) t
  intro z hz
  obtain ⟨i,hi⟩ := hz.1
  exact (startQ (p i).1).coe_nonneg.trans_lt hi.1.1

variable [IsProbabilityMeasure P] (W : WhiteNoise P F)
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    {j : ℕ → ℕ} (B : ∀ n, Raw (Pn n) (Fn n) (j n)) (hj : Tendsto j atTop atTop)

include hj in
theorem native_linear (p : ι → Sheet c) (w : ι → ℝ) :
    TendstoInDistribution
      (fun n ω => ∑ i, w i * rawArray (B n) c ω (p i)) atTop
      (fun ω => ∑ i, w i * whiteArray W c ω (p i)) Pn P := by
  have hm (n) := rawArray_meas (B n) c
  have hw := whiteArray_meas W c
  apply TendstoInDistribution.of_tendsto_charFun
  · intro n
    exact (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      ((measurable_pi_apply (p i)).comp (hm n))).aemeasurable
  · exact (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      ((measurable_pi_apply (p i)).comp hw)).aemeasurable
  · intro t
    rw [white_linear_cf]
    refine ((prod_limit (planeBox ∘ p) w t).comp hj).congr' (.of_forall fun n => ?_)
    exact (raw_cf (B n) p w t).symm

include hj in
theorem native_coordinate (p : Sheet c) :
    TendstoInDistribution (fun n ω => rawArray (B n) c ω p)
      atTop (fun ω => whiteArray W c ω p) Pn P := by
  simpa using native_linear W B hj (fun _ : Unit => p) (fun _ => 1)

include hj in
theorem native_limit_map (c : Side) (ν : ProbabilityMeasure (Sheet c → ℝ))
    (h : TendstoInDistribution (fun n => rawArray (B n) c)
      atTop id Pn (ν : Measure (Sheet c → ℝ))) : (ν : Measure _) = P.map (whiteArray W c) := by
  refine IsProjectiveLimit.unique (α := fun _ : Sheet c => ℝ)
    (P := fun I : Finset (Sheet c) => (ν : Measure (Sheet c → ℝ)).map I.restrict) (fun _ => rfl) ?_
  intro I
  classical
  rw [Measure.map_map I.measurable_restrict (whiteArray_meas W c)]
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (I.measurable_restrict.comp (whiteArray_meas W c)),
    Measure.map_map L.continuous.measurable I.measurable_restrict]
  let b := Pi.basisFun ℝ (↥I)
  have he (X : ↥I → ℝ) : L X = ∑ i, L (b i) * X i := by
    calc
      _ = L (∑ i, X i • b i) := by rw [show (∑ i, X i • b i) = X by simpa [b] using b.sum_repr X]
      _ = _ := by simp [map_sum,mul_comm]
  rw [show ⇑L = (fun X : ↥I → ℝ => ∑ i, L (b i) * X i) from funext he]
  let f : (Sheet c → ℝ) → ℝ := fun X => ∑ i : I, L (b i) * X i.val
  have hf : Continuous f := by unfold f; fun_prop
  exact tendsto_nhds_unique
    ((native_linear W B hj (fun i : I => i.val) (fun i => L (b i))).tendsto_charFun 1)
    ((h.continuous_comp hf).tendsto_charFun 1)

include hj in
theorem native_noise_array_marginal (c : Side) :
    TendstoInDistribution (fun n => rawArray (B n) c) atTop
      (whiteArray W c) Pn P ∧ TightRV Pn (fun n => rawArray (B n) c) := by
  have ht : TightRV Pn (fun n => rawArray (B n) c) :=
    tight_countable fun i => tight_of_distribution (native_coordinate W B hj i)
  have hm n := rawArray_meas (B n) c
  refine ⟨⟨fun n => (hm n).aemeasurable,(whiteArray_meas W c).aemeasurable,?_⟩,ht⟩
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  have hs : TightRV (fun n => Pn (φ n)) (fun n => rawArray (B (φ n)) c) := by
    intro ε hε
    obtain ⟨K,hK,hi⟩ := ht ε hε
    exact ⟨K,hK,fun n => hi (φ n)⟩
  obtain ⟨ν,ψ,hψ,hl⟩ := hs.subseq (fun n => hm (φ n))
  have he := native_limit_map W (fun n => B (φ (ψ n)))
    (hj.comp (hφ.comp hψ.tendsto_atTop)) c ν hl
  refine ⟨ψ,?_⟩
  have heq : ((ν:Measure _).map id).toProbabilityMeasure =
      (P.map (whiteArray W c)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_id.trans he)
  rw [← heq]
  exact hl.tendsto

variable {Z : ∀ n, Ωn n → Vec d}

include hj in
theorem native_driver_limit
    (hz : ∀ n, Measurable (Z n)) (ht : TightRV Pn Z)
    (hv : ∀ n t, Measurable[Fn n t] (view d t ∘ Z n)) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : WhiteNoise (law q) (whiteFil W hy (fields_meas q))),
      StrictMono φ ∧ (∀ A, R.value A = W.value A ∘ old q) ∧
      (∀ c, whiteArray W c ∘ old q = whiteArray R c) ∧
      Represents (law q) (fields q) (whiteFil W hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (Z (φ n) ω, rawArray (B (φ n)) .all ω)) atTop
        (fun ω => (fields q ω,whiteArray R .all ω)) (fun n => Pn (φ n)) (law q) := by
  obtain ⟨hm,ht'⟩ := native_noise_array_marginal W B hj .all
  obtain ⟨φ,q,hφ,hy,hl⟩ := joint_extension (whiteArray_meas W .all)
    (fun n => rawArray_meas (B n) .all) hz ht hm ht'
  have hi : WhiteCuts W (law q) (fields q) (old q) := by
    intro r hr
    let t := (r:ℝ).toNNReal
    have hf : Continuous (atCut d t (whiteProj (.past r))) :=
      (continuous_pi fun i => (pastField_cont _).comp
        ((continuous_apply i).comp continuous_snd)).prodMk ((cont_white _).comp continuous_fst)
    apply pass_factor hf ((cont_white (.future r)).comp continuous_fst) hl
    intro n
    exact indep_of_indep_of_le ((B (φ n)).future t)
      ((hv (φ n) t).prodMk (raw_past (B (φ n)) r hr)).comap_le
      (raw_future (B (φ n)) r hr).comap_le
  exact ⟨φ,q,hy,liftedWhite W hy (fields_meas q) hi,hφ,fun _ => rfl,fun _ => rfl,
    represents _ _,hl.continuous_comp continuous_swap⟩


def fieldVector (v : Fin d → Paths.Field Ω) (ω : Ω) : Vec d :=
  fun i => path (v i) ω

theorem fieldVector_past [F.IsComplete P] {v : Fin d → Paths.Field Ω}
    (hp : ∀ i, Paths.PredictableField F.predictable (v i))
    (hv : ∀ i, ∀ᵐ ω ∂P, Valid (slices (v i) ω)) (t : ℝ≥0) :
    Measurable[F t] (view d t ∘ fieldVector v) := by
  apply @Measurable.of_eval Ω (Fin d) (fun _ => SeqR) (F t) _
  intro i
  apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (F t) _
  rintro ⟨m,c⟩
  change Measurable[F t] (fun ω => pastField t (path (v i) ω) (m,c))
  by_cases h : 2 ≤ c.1 ∧ start m c ≤ t
  · simp only [pastField,ite_eq_left h]
    exact (field_known (hp i) (path_rep (hv i)) h.1 m).mono (F.mono h.2) le_rfl
  simp only [pastField,ite_eq_right h]
  exact measurable_const

include hj in
theorem native_predictable_driver [∀ n, (Fn n).IsComplete (Pn n)]
    (v : ∀ n, Fin d → Paths.Field (Ωn n))
    (hp : ∀ n i, Paths.PredictableField (Fn n).predictable (v n i))
    (hv : ∀ n i, ∀ᵐ ω ∂Pn n, Valid (slices (v n i) ω))
    (ht : TightRV Pn (fun n => fieldVector (v n))) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure (Ω × Vec d))
      (hy : MeasurePreserving (old q) (law q) P)
      (R : WhiteNoise (law q) (whiteFil W hy (fields_meas q))),
      StrictMono φ ∧ (∀ A, R.value A = W.value A ∘ old q) ∧
      (∀ c, whiteArray W c ∘ old q = whiteArray R c) ∧
      Represents (law q) (fields q) (whiteFil W hy (fields_meas q)) ∧
      TendstoInDistribution
        (fun n ω => (fieldVector (v (φ n)) ω, rawArray (B (φ n)) .all ω)) atTop
        (fun ω => (fields q ω,whiteArray R .all ω)) (fun n => Pn (φ n)) (law q) := by
  refine native_driver_limit W B hj ?_ ht (fun n => fieldVector_past (hp n) (hv n))
  exact fun n => measurable_pi_iff.mpr fun i =>
    path_meas (P := Pn n) (hp n i) (path_rep (hv n i))

end Group17.Noise

#check Group17.Noise.native_noise_array_marginal
#check Group17.Noise.native_driver_limit
#check Group17.Noise.native_predictable_driver
#print axioms Group17.Noise.rawArray_toPlane
#print axioms Group17.Noise.rawArray_version
#print axioms Group17.Noise.raw_cf
#print axioms Group17.Noise.native_noise_array_marginal
#print axioms Group17.Noise.native_driver_limit
#print axioms Group17.Noise.native_predictable_driver
