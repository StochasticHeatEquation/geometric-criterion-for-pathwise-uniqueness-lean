import Unified.Theory11.ExternalVector14
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Unified.Stable Unified.Tail TopologicalSpace
open scoped ENNReal NNReal Topology Classical
namespace SHEG14.Selected
variable {Ω ι E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {n : ℕ} {N : Ω → Measure Point} {c : Windows n → Ω → ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0} {M J : ℝ≥0 → Ω → E} {b : HilbertBasis ι ℝ E}

/-- Vector convergence on the original probability space, without specifying a basis. -/
def VectorLimit (P : Measure Ω) (n : ℕ) (N : Ω → Measure Point)
    (H : ℝ≥0 → Ω → ℝ → E) (T : ℝ≥0) (M : ℝ≥0 → Ω → E) :=
  ∀ R : ℝ≥0, ∀ l : ℝ, 0 < l → Tendsto
    (fun k => P {ω | ∃ t ≤ R, ENNReal.ofReal l <
      ‖vectorPiece n N H T k t ω - M t ω‖ₑ}) atTop (𝓝 0)

theorem VectorLimit.extract (u : VectorLimit P n N H T M)
    (v : VectorLimit P n N H T J) :
    ∃ a : ℕ → ℕ, ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun k => vectorPiece n N H T (a k) t ω) atTop (𝓝 (M t ω)) ∧
      Tendsto (fun k => vectorPiece n N H T (a k) t ω) atTop (𝓝 (J t ω)) := by
  let ε := fun k : ℕ => 1 / ((k:ℝ)+1)
  let bad := fun (X : ℝ≥0 → Ω → E) (k j : ℕ) => {ω | ∃ t ≤ (k:ℝ≥0),
    ENNReal.ofReal (ε k) < ‖vectorPiece n N H T j t ω - X t ω‖ₑ}
  have step (k : ℕ) : ∃ j, P (bad M k j ∪ bad J k j) < (2:ℝ≥0∞)⁻¹ ^ k := by
    have he : 0 < ε k := by unfold ε; positivity
    have hh := (u k _ he).add (v k _ he)
    rw [zero_add] at hh
    obtain ⟨j,hj⟩ := (hh.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 2⁻¹ ^ k from
      pos_iff_ne_zero.mpr (pow_ne_zero k (ENNReal.inv_ne_zero.mpr (by norm_num)))))).exists
    exact ⟨j,(measure_union_le _ _).trans_lt hj⟩
  choose a ha using step
  have hs : (∑' k, P (bad M k (a k) ∪ bad J k (a k))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (ha k).le)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  refine ⟨a,?_⟩
  filter_upwards [ae_eventually_notMem hs] with ω hw t
  have lim (X : ℝ≥0 → Ω → E) (hx : ∀ᶠ k in atTop, ω ∉ bad X k (a k)) :
      Tendsto (fun k => vectorPiece n N H T (a k) t ω) atTop (𝓝 (X t ω)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have ht : ∀ᶠ k : ℕ in atTop, t ≤ (k:ℝ≥0) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)
    filter_upwards [ht,hx,tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hδ)] with k hk hx' hδ'
    rw [dist_eq_norm]
    have hbound : ‖vectorPiece n N H T (a k) t ω - X t ω‖ₑ ≤ ENNReal.ofReal (ε k) :=
      le_of_not_gt fun he => hx' ⟨t,hk,he⟩
    rw [← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (by unfold ε; positivity)] at hbound
    exact hbound.trans_lt hδ'
  exact ⟨lim M (hw.mono fun _ hk h => hk (Or.inl h)),
    lim J (hw.mono fun _ hk h => hk (Or.inr h))⟩

theorem VectorLimit.unique (u : VectorLimit P n N H T M) (v : VectorLimit P n N H T J) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  obtain ⟨_,h⟩ := u.extract v
  filter_upwards [h] with ω hω t
  exact tendsto_nhds_unique (hω t).1 (hω t).2

theorem physical_iff_vector [Countable ι] (hn : 0 < n) (law : Law n P F N c)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (b : HilbertBasis ι ℝ E) :
    HilbertRead n P N b H T J ↔ VectorLimit P n N H T J := by
  refine ⟨fun h R _ hl => vector_ucp hn law p hf h R hl,fun v => ?_⟩
  obtain ⟨A,hA,_,hu,_⟩ := vector_exists hn law p hf b
  exact hA.change (EventuallyEq.refl _ _) (VectorLimit.unique (M:=A) hu v)

/-- Conditional bounds for the supplied physical limit and the original past. -/
theorem VectorLimit.bound [Countable ι] (u : VectorLimit P n N H T M)
    (hn : 0 < n) (law : Law n P F N c) (p : Pred F H)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (b : HilbertBasis ι ℝ E) :
    Noise.Estimates P F M H T 2 1 6400 ∧
    ∀ r : ℝ≥0, r ≤ T → ∀ᵐ ω ∂P,
      condLExp (F r) P (fun ξ => maximum r T M ξ ^ (1:ℝ)) ω ≤
        6400 * condLExp (F r) P
          (fun ξ => (clock 2 0 T H ξ - clock 2 0 r H ξ) ^ ((1:ℝ)/2)) ω := by
  obtain ⟨A,_,hA,unique⟩ := external_physical hn law b p hf
  have est := estimates_ae (unique M ((physical_iff_vector hn law p hf b).mpr u)) hA
  exact ⟨est,fun _ hr => est.difference hf hr⟩

theorem VectorLimit.error [Countable ι] {K : ℝ≥0 → Ω → ℝ → E}
    (u : VectorLimit P n N H T M) (v : VectorLimit P n N K T J)
    (hn : 0 < n) (law : Law n P F N c) (p : Pred F H) (q : Pred F K)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (kf : ∀ᵐ ω ∂P, clock 2 0 T K ω ≠ ∞)
    (b : HilbertBasis ι ℝ E) (r : ℝ≥0) (l : ℝ) (hl : 0 < l) (d : ℝ≥0∞) :
    P {ω | ENNReal.ofReal l < maximum r T (M-J) ω} ≤
      3200 * (d / ENNReal.ofReal (l^2) + P {ω | d < clock 2 r T (H-K) ω}) :=
  (external_difference (r:=r) hn law p q hf kf
    ((physical_iff_vector hn law p hf b).mpr u)
    ((physical_iff_vector hn law q kf b).mpr v)).2 l hl d

/-- Every representative satisfying the physical convergence test is a.e. cadlag. -/
theorem original_cadlag [Countable ι] (hn : 0 < n) (law : Law n P F N c)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (u : HilbertRead n P N b H T M) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω) := by
  obtain ⟨R,hR,D',_,d,e,f⟩ := external_extension hn law
  let G := SHEUnified.G20Desc.usual
    (SHEUnified.G20Desc.together F SHEUnified.G20Desc.rainHistory) R
  letI : @IsProbabilityMeasure _
      (SHEUnified.G20Desc.ambient R) (SHEUnified.G20Desc.completedLaw R) :=
    SHEUnified.G20Desc.completed_probability (P := R)
  have hC := SHEUnified.G20Desc.usual_complete
    (SHEUnified.G20Desc.together F SHEUnified.G20Desc.rainHistory) R
  have hr : G.IsRightContinuous := by unfold G; infer_instance
  obtain ⟨A,j,_,_,unique⟩ := (construct (m := SHEUnified.G20Desc.ambient R)
    (P := SHEUnified.G20Desc.completedLaw R) (F := G) (T := T)
    b D' hn (up_pred (mU := SHEUnified.G20Desc.ambient R) (F' := G) f p)
    (up_finite (mU := SHEUnified.G20Desc.ambient R) d hf)).2
  apply (Projection.ae (mU := SHEUnified.G20Desc.ambient R)
    (R := SHEUnified.G20Desc.completedLaw R) d
    (B := fun ω => IsCadlag (fun t => M t ω))).mp
  have lifted := extend_read (mU := SHEUnified.G20Desc.ambient R)
    (R := SHEUnified.G20Desc.completedLaw R) (F' := G) (D := D') (hn := hn) d e u
  filter_upwards [unique _ lifted] with z hz
  have h : (fun t => A t z) = (fun t => M t z.1) := funext hz
  rw [← h]
  exact j.2.1 z

section Complete
variable [F.IsComplete P]

theorem limit_meas (t : ℝ≥0) {Y : ℕ → Ω → E} {Z : Ω → E}
    (h : ∀ k, Measurable[F t] (Y k))
    (he : ∀ᵐ ω ∂P, Tendsto (fun k => Y k ω) atTop (𝓝 (Z ω))) :
    Measurable[F t] Z := by
  rw [ae_iff] at he
  have hz := Filtration.IsComplete.measurableSet_of_null (𝓕:=F) he t
  have htrim := (trim_measurableSet_eq (μ := P) (F.le t) hz).trans he
  letI : MeasurableSpace Ω := F t
  apply measurable_of_tendsto_metrizable_ae (μ:=P.trim (F.le t)) h
  rw [ae_iff]
  exact htrim

theorem past_eval (law : Law n P F N c) (t : ℝ≥0) (A : Windows n)
    (ht : ∀ z ∈ A.val, z.1 ≤ t) :
    Measurable[F t] (fun ω => N ω A.val) := by
  have hm : Measurable[F t] (fun ω => (c A ω : ℝ≥0∞)) :=
    (measurable_of_countable (f:=fun k : ℕ => (k:ℝ≥0∞))).comp (law.past t A ht)
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hm hS)
  filter_upwards [law.version A] with ω hω
  simp only [mem_preimage,hω]

theorem past_integral (law : Law n P F N c) (t : ℝ≥0) (A : Windows n)
    (ht : ∀ z ∈ A.val, z.1 ≤ t) {g : Ω × Point → E}
    (hg : Measurable[(F t).prod inferInstance] g) :
    Measurable[F t] (fun ω => ∫ z in A.val, g (ω,z) ∂N ω) := by
  have he := past_eval law t A ht
  have hr : Measurable[F t] (fun ω => (N ω).restrict A.val) := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [Measure.restrict_apply hS]
    exact past_eval law t ⟨S ∩ A.val,hS.inter A.property.1,
      ne_top_of_le_ne_top A.property.2 (measure_mono inter_subset_right)⟩ (fun z hz => ht z hz.2)
  let K (j : ℕ) : Kernel[F t] Ω Point := by
    letI : MeasurableSpace Ω := F t
    exact ⟨fun ω => if N ω A.val ≤ (j:ℝ≥0∞) then (N ω).restrict A.val else 0,
      Measurable.ite (measurableSet_le he measurable_const) hr measurable_const⟩
  have hk (j) : IsFiniteKernel (K j) := by
    refine ⟨⟨(j:ℝ≥0∞),lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _),fun ω => ?_⟩⟩
    change (if N ω A.val ≤ (j:ℝ≥0∞) then (N ω).restrict A.val else
      (0 : Measure Point)) univ ≤ _
    split_ifs with hx
    · simpa only [Measure.restrict_apply .univ,univ_inter] using hx
    simp
  refine limit_meas (P:=P) (F:=F) t
    (Y:=fun j ω => ∫ z, g (ω,z) ∂K j ω) (fun j => ?_) ?_
  · let : MeasurableSpace Ω := F t
    have : IsFiniteKernel (K j) := hk j
    exact (hg.stronglyMeasurable.integral_kernel_prod_right' (κ:=K j)).measurable
  filter_upwards [law.version A] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (c A ω)] with j hj
  have hle : N ω A.val ≤ (j:ℝ≥0∞) := hω.trans_le (by exact_mod_cast hj)
  have h : K j ω = (N ω).restrict A.val := by
    change (if N ω A.val ≤ (j:ℝ≥0∞) then (N ω).restrict A.val else (0 : Measure Point)) = _
    exact if_pos hle
  rw [h]

theorem clipped_meas (p : Pred F H) (t T : ℝ≥0) (n k : ℕ) :
    Measurable[(F t).prod inferInstance] (fun x : Ω × Point =>
      body n k H T x.1 (min x.2.1 t,x.2.2)) := by
  have hp := crop_pred p n k
  let : MeasurableSpace Ω := F t
  have hmin : Measurable (fun x : Ω × Point => min x.2.1 t) :=
    measurable_snd.fst.min measurable_const
  have sub : Measurable (fun x : Ω × Point =>
      ((⟨min x.2.1 t,mem_Iic.mpr (min_le_right x.2.1 t)⟩ : Iic t),x.1)) :=
    (hmin.subtype_mk (p := fun s => s ∈ Iic t)
      (h := fun x => mem_Iic.mpr (min_le_right x.2.1 t))).prodMk measurable_fst
  have hpre : Measurable[(F t).prod inferInstance,F.predictable]
      (fun x : Ω × Point => (min x.2.1 t,x.1)) :=
    (measurable_inclusion_predictable (𝓕:=F) (i:=t)).comp sub
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun x : Ω × Point => crop n k H (min x.2.1 t) x.1 x.2.2.1) :=
    Measurable.comp hp (hpre.prodMk measurable_snd.snd.fst)
  exact Measurable.ite ((measurableSet_eq_fun measurable_snd.snd.snd measurable_const).inter
    (hmin measurableSet_Ioc)) ((measurable_const (a:=1/(n:ℝ))).smul hm) measurable_const

theorem piece_adapted (hn : 0 < n) (law : Law n P F N c) (p : Pred F H) (k : ℕ) :
    Adapted F (vectorPiece n N H T k) := by
  intro t
  let A : Windows n := ⟨{z : Point | z.1 ≤ t} ∩ spanningSets (rate n) k,
    (measurableSet_le measurable_fst measurable_const).inter (measurableSet_spanningSets _ _),
    ne_top_of_le_ne_top (measure_spanningSets_lt_top _ _).ne (measure_mono inter_subset_right)⟩
  let g := fun x : Ω × Point => body n k H T x.1 (min x.2.1 t,x.2.2)
  have hg : Measurable[(F t).prod inferInstance] g := clipped_meas p t T n k
  have eq (ω : Ω) (ν : Measure Point) :
      (∫ z in {z : Point | z.1 ≤ t}, body n k H T ω z ∂ν) =
        ∫ z in A.val, g (ω,z) ∂ν := by
    have ht : MeasurableSet {z : Point | z.1 ≤ t} :=
      measurableSet_le measurable_fst measurable_const
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ht
      (show A.val ⊆ {z : Point | z.1 ≤ t} from inter_subset_left) ?_).trans ?_
    · intro z hz
      have hs : z ∉ spanningSets (rate n) k := fun h => hz.2 ⟨hz.1,h⟩
      exact norm_eq_zero.mp (le_antisymm (by
        simpa only [indicator_of_notMem hs] using norm_body hn H T k ω z) (norm_nonneg _))
    · apply setIntegral_congr_fun A.property.1
      intro z hz
      change body n k H T ω z = body n k H T ω (min z.1 t,z.2)
      rw [min_eq_left (show z.1 ≤ t from hz.1)]
  have h₁ := past_integral law t A (fun _ h => h.1) hg
  have h₂ : Measurable[F t] (fun ω => ∫ z in A.val, g (ω,z) ∂rate n) := by
    let : MeasurableSpace Ω := F t
    exact (hg.stronglyMeasurable.integral_prod_right' (ν:=(rate n).restrict A.val)).measurable
  change Measurable[F t] (fun ω => vectorPiece n N H T k t ω)
  simp_rw [vectorPiece,eq]
  exact h₁.sub h₂

theorem VectorLimit.adapted (h : VectorLimit P n N H T M) (hn : 0 < n)
    (law : Law n P F N c) (p : Pred F H) : Adapted F M := by
  obtain ⟨a,ha⟩ := h.extract h
  intro t
  exact limit_meas (P:=P) (F:=F) t (fun j => piece_adapted (T:=T) hn law p (a j) t)
    (ha.mono fun ω hω => (hω t).1)

/-- A cadlag version on the original filtered probability space. -/
theorem raw_integral [Countable ι] (hn : 0 < n) (law : Law n P F N c)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (b : HilbertBasis ι ℝ E) :
    ∃ M, Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      HilbertRead n P N b H T M ∧ VectorLimit P n N H T M ∧
      Noise.Estimates P F M H T 2 1 6400 ∧
      ∀ J, VectorLimit P n N H T J → ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  obtain ⟨A,hA,est,_⟩ := external_physical hn law b p hf
  let good := fun ω => IsCadlag (fun t => A t ω)
  let M := fun t ω => if good ω then A t ω else 0
  have eq : ∀ᵐ ω ∂P, ∀ t, A t ω = M t ω := by
    filter_upwards [original_cadlag hn law p hf hA] with ω hω t
    exact (if_pos (show good ω from hω)).symm
  have hc (ω) : IsCadlag (fun t => M t ω) := by
    by_cases h : good ω
    · simpa only [M,if_pos h] using (show IsCadlag (fun t => A t ω) from h)
    · simpa only [M,if_neg h] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:E))).isCadlag
  have hm := hA.change (EventuallyEq.refl _ _) eq
  have hu := (physical_iff_vector hn law p hf b).mp hm
  exact ⟨M,hu.adapted hn law p,hc,hm,hu,estimates_ae eq est,fun _ h => hu.unique h⟩

end Complete
end SHEG14.Selected
