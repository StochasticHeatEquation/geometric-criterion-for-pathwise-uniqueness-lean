import GridT

/-! Complete space of predictable fields with an exponential time discount
for the actual horizon. The representative is recovered by a summable
subsequence on the original product measure. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T η : ℝ}
    {u v : ℝ≥0 → Ω → ℝ → ℝ} {f : ℝ × Ω × ℝ → ℝ}

def disc (η : ℝ) (f : ℝ × Ω × ℝ → ℝ) (z : ℝ × Ω × ℝ) :=
  Real.sqrt (weight η z.1) * f z

def series (P : Measure Ω) (F : Filtration ℝ≥0 m) (T η : ℝ) : Set (Lp ℝ 2 (planeNoise P)) :=
  {x | ∃ u, PredictableField F u ∧ (x : ℝ × Ω × ℝ → ℝ) =ᵐ[planeNoise P] disc η (frame T u)}

theorem series_zero (P : Measure Ω) (F : Filtration ℝ≥0 m) (T η : ℝ) :
    0 ∈ series P F T η := by
  refine ⟨0,measurable_const,(Lp.coeFn_zero ℝ 2 (planeNoise P)).trans ?_⟩
  filter_upwards with z
  simp [disc,frame_value,ite_self]

theorem series_closed (P : Measure Ω) (F : Filtration ℝ≥0 m) (T η : ℝ) :
    IsClosed (series P F T η) := by
  apply isClosed_of_closure_subset
  intro y hy
  choose x hx hd using fun n : ℕ => Metric.mem_closure_iff.mp hy ((1/2:ℝ)^n) (by positivity)
  have h : Summable fun n => ‖x n - y‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro n
    rw [← dist_eq_norm,dist_comm]
    exact (hd n).le
  unfold series at hx
  simp only [mem_ofPred_eq] at hx
  choose H p e using hx
  let V := fun (s : ℝ≥0) (ω : Ω) (l : ℝ) => limUnder atTop (fun n => H n s ω l)
  refine ⟨V,?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have h' (n : ℕ) : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => H n q.1.1 q.1.2 q.2) := p n
    exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (h' n).stronglyMeasurable)).measurable
  filter_upwards [Local20.ae_summable_error h,ae_all_iff.mpr e] with z hz he
  have ht : Tendsto (fun n => x n z) atTop (𝓝 (y z)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hz.tendsto_atTop_zero
  have h₀ := (Real.sqrt_pos.mpr (weight_pos η z.1)).ne'
  by_cases hs : z.1 ∈ Ioo 0 T
  · have ht' : Tendsto (fun n => H n z.1.toNNReal z.2.1 z.2.2) atTop
        (𝓝 (y z / Real.sqrt (weight η z.1))) := by
      refine (ht.div_const _).congr' (Eventually.of_forall fun n => ?_)
      simp only [he n,disc,frame_value,ite_eq_left hs,mul_div_cancel_left₀ _ h₀]
    simp only [disc,frame_value,ite_eq_left hs,V,ht'.limUnder_eq,mul_div_cancel₀ _ h₀]
  · refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    simp only [he n,disc,frame_value,ite_eq_right hs]

theorem disc_mem (hη : 0 ≤ η) (hf : MemLp f 2 (planeNoise P)) (cf : confined T f) :
    MemLp (disc η f) 2 (planeNoise P) := by
  have hm : Measurable (fun z : ℝ × Ω × ℝ => Real.sqrt (weight η z.1)) := by
    unfold weight; fun_prop
  apply (memLp_two_iff_integrable_sq
    (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)).mpr
  refine (weighted_mem hf cf hη).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.mul_apply,mul_pow,Real.sq_sqrt (weight_pos _ _).le]

theorem recover_mem (hη : 0 ≤ η) (p : PredictableField F u)
    {x : Lp ℝ 2 (planeNoise P)} (he : (x : ℝ × Ω × ℝ → ℝ) =ᵐ[planeNoise P] disc η (frame T u)) :
    MemLp (frame T u) 2 (planeNoise P) := by
  have h₀ := Real.sqrt_pos.mpr (weight_pos η T)
  refine (Lp.memLp x).of_le_mul (c := (Real.sqrt (weight η T))⁻¹)
    (window_pred T p).measurable_zeroExtend.aestronglyMeasurable ?_
  filter_upwards [he] with z hz
  rw [hz,disc,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),← mul_assoc]
  by_cases hs : z.1 ∈ Ioo 0 T
  · apply le_mul_of_one_le_left (norm_nonneg _)
    rw [inv_mul_eq_div,le_div_iff₀ h₀,one_mul]
    apply Real.sqrt_le_sqrt
    unfold weight
    exact Real.exp_le_exp.mpr (by nlinarith [hs.2])
  · simp [frame_confined T u z hs]

theorem disc_dist {x y : Lp ℝ 2 (planeNoise P)}
    (hx : (x : ℝ × Ω × ℝ → ℝ) =ᵐ[planeNoise P] disc η (frame T u))
    (hy : (y : ℝ × Ω × ℝ → ℝ) =ᵐ[planeNoise P] disc η (frame T v)) :
    ‖x-y‖ ^ 2 = energy P η (frame T u - frame T v) := by
  rw [lp_square]
  unfold energy
  apply integral_congr_ae
  filter_upwards [hx,hy,Lp.coeFn_sub x y] with z ha hb hc
  simp only [hc,Pi.sub_apply,ha,hb,disc,← mul_sub,mul_pow,Real.sq_sqrt (weight_pos _ _).le]

theorem grid_fixed (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ) (hη : 0 ≤ η)
    (K : (ℝ≥0 → Ω → ℝ → ℝ) → (ℝ≥0 → Ω → ℝ → ℝ) → Prop)
    (step : ∀ H, PredictableField F H → MemLp (frame T H) 2 (planeNoise P) →
      ∃ Y, PredictableField F Y ∧ MemLp (frame T Y) 2 (planeNoise P) ∧ K H Y)
    (half : ∀ H V Y Z, K H Y → K V Z →
      energy P η (frame T Y - frame T Z) ≤ (1/4) * energy P η (frame T H - frame T V)) :
    ∃ H Y, PredictableField F H ∧ MemLp (frame T H) 2 (planeNoise P) ∧ K H Y ∧
      frame T H =ᵐ[planeNoise P] frame T Y := by
  have repr (x : series P F T η) : ∃ H, PredictableField F H ∧
      (x.val : ℝ × Ω × ℝ → ℝ) =ᵐ[planeNoise P] disc η (frame T H) := x.property
  choose H p h using repr
  choose Y q i k using fun x => step (H x) (p x) (recover_mem hη (p x) (h x))
  have ii (x) := disc_mem hη (i x) (frame_confined _ _)
  let Z := fun x => (ii x).toLp _
  have hz (x) : (Z x : ℝ × Ω × ℝ → ℝ) =ᵐ[planeNoise P] disc η (frame T (Y x)) :=
    (ii x).coeFn_toLp
  let f : series P F T η → series P F T η := fun x => ⟨Z x,Y x,q x,hz x⟩
  have hf : ContractingWith (1/2) f := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have ht := half _ _ _ _ (k x) (k y)
    rw [← disc_dist (hz x) (hz y),← disc_dist (h x) (h y)] at ht
    change dist (Z x) (Z y) ≤ _ * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    apply le_of_sq_le_sq _ (by positivity)
    linarith
  let : CompleteSpace (series P F T η) := (series_closed P F T η).completeSpace_coe
  let : Nonempty (series P F T η) := ⟨⟨0,series_zero P F T η⟩⟩
  let x := ContractingWith.fixedPoint f hf
  have hfix : Z x = x.val := congrArg Subtype.val (show f x = x from hf.fixedPoint_isFixedPt)
  have hout := hz x
  rw [hfix] at hout
  refine ⟨H x,Y x,p x,recover_mem hη (p x) (h x),k x,?_⟩
  filter_upwards [hout,h x] with z hw he
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr (weight_pos η z.1)).ne' (he.symm.trans hw)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.grid_fixed
#print axioms Unified.Theory12.DC30.grid_fixed
