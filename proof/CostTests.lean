import FiniteSplice

/- A fixed countable family of bounded continuous probes detects the
entire weighted variation for states with continuous densities. -/
open MeasureTheory Set Filter Unified SheTheorem TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

noncomputable def trim (s : ℝ) := min 1 (max (-1) s)

theorem trimBound (s : ℝ) : |trim s| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

noncomputable def testHeat (u : C(ℝ,ℝ)) (z : ℝ) := heatKernel 128 z * trim (u z)

theorem testHeatBound (u : C(ℝ,ℝ)) (z : ℝ) : ‖testHeat u z‖ ≤ heatKernel 128 0 := by
  rw [testHeat,Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _)]
  exact (mul_le_of_le_one_right (heatKernel_nonneg _ _) (trimBound _)).trans
    (heatKernel_le_at_zero (by norm_num) _)

theorem testHeatCont (u : C(ℝ,ℝ)) : Continuous (testHeat u) :=
  (continuous_heatKernel (by norm_num : (0:ℝ)<128)).mul
    (continuous_const.min (continuous_const.max u.continuous))

noncomputable def readTest (ν : FiniteMeasure ℝ) (u : C(ℝ,ℝ)) :=
  ∫ z, testHeat u z ∂(ν : Measure ℝ)

theorem readTestMeas (u : C(ℝ,ℝ)) : Measurable (fun ν => readTest ν u) := by
  let g := BoundedContinuousFunction.mkOfBound (⟨testHeat u,testHeatCont u⟩ : C(ℝ,ℝ))
    (heatKernel 128 0 + heatKernel 128 0) (fun x y =>
      (dist_le_norm_add_norm _ _).trans (add_le_add (testHeatBound u x) (testHeatBound u y)))
  exact SHEClosed.Conditional.pairing_measurable g

theorem readTestCont (ν : FiniteMeasure ℝ) : Continuous (readTest ν) := by
  apply continuous_iff_seqContinuous.mpr
  intro a u h
  apply tendsto_integral_of_dominated_convergence (fun _ => heatKernel 128 0)
    (fun n => (testHeatCont (a n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (testHeatBound (a n)))
  filter_upwards with z
  have e : Continuous (fun u : C(ℝ,ℝ) => testHeat u z) := by
    unfold testHeat trim
    fun_prop
  exact (e.tendsto u).comp h

noncomputable def trial (ν : FiniteMeasure ℝ) (i : ℕ) :=
  readTest ν (denseSeq C(ℝ,ℝ) i)

theorem trialMeas : Measurable trial := Measurable.of_eval fun _ => readTestMeas _

variable {ν ξ : FiniteMeasure ℝ} {f g : ℝ → ℝ≥0}

theorem readDensity (mf : Measurable f) (d : (ν : Measure ℝ) = Paths.densityMeasure f)
    (u : C(ℝ,ℝ)) :
    Integrable (fun z => (f z:ℝ) * testHeat u z) ∧
      readTest ν u = ∫ z, (f z:ℝ) * testHeat u z := by
  have i := (densitySigned mf d).1
  constructor
  · exact i.mul_bdd (testHeatCont u).aestronglyMeasurable (ae_of_all _ (testHeatBound u))
  · unfold readTest
    rw [d,Paths.densityMeasure,integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.coe_lt_top)]
    simp only [ENNReal.coe_toReal,smul_eq_mul]

theorem readSub (mf : Measurable f) (mg : Measurable g)
    (d : (ν : Measure ℝ) = Paths.densityMeasure f) (e : (ξ : Measure ℝ) = Paths.densityMeasure g)
    (u : C(ℝ,ℝ)) :
    Integrable (fun z => ((f z:ℝ)-g z) * testHeat u z) ∧
    readTest ν u - readTest ξ u = ∫ z, ((f z:ℝ)-g z)*testHeat u z := by
  obtain ⟨i,p⟩ := readDensity mf d u
  obtain ⟨j,q⟩ := readDensity mg e u
  rw [p,q,← integral_sub i j]
  simp_rw [sub_mul]
  exact ⟨i.sub j,trivial⟩

theorem variationRead (mf : Measurable f) (mg : Measurable g)
    (d : (ν : Measure ℝ) = Paths.densityMeasure f) (e : (ξ : Measure ℝ) = Paths.densityMeasure g) :
    Integrable (fun z => |(f z:ℝ)-g z| * heatKernel 128 z) ∧
      spliceCost ν ξ = ∫ z, |(f z:ℝ)-g z| * heatKernel 128 z := by
  refine ⟨?_,variationDensity mf mg d e _⟩
  have i := ((densitySigned mf d).1.sub (densitySigned mg e).1).abs
  have hp : (0:ℝ)<128 := by norm_num
  exact i.mul_bdd (continuous_heatKernel hp).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]; exact heatKernel_le_at_zero hp _)

theorem trialCostBound (a : ν ∈ Shift.regularMeasures) (b : ξ ∈ Shift.regularMeasures)
    (i : ℕ) : trial ν i - trial ξ i ≤ spliceCost ν ξ := by
  obtain ⟨f,mf,d⟩ := a
  obtain ⟨g,mg,e⟩ := b
  let u := denseSeq C(ℝ,ℝ) i
  obtain ⟨j,p⟩ := readSub mf.measurable mg.measurable d e u
  obtain ⟨k,q⟩ := variationRead mf.measurable mg.measurable d e
  change readTest ν u - readTest ξ u ≤ _
  rw [p,q]
  refine integral_mono j k fun z => ?_
  refine (le_abs_self _).trans ?_
  rw [testHeat,abs_mul,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (heatKernel_nonneg _ _) (trimBound _))
    (abs_nonneg _)


theorem trimSign (z : ℝ) : ∀ᶠ n : ℕ in atTop, z * trim (n*z) = |z| := by
  rcases lt_trichotomy z 0 with h|h|h
  · obtain ⟨N,hN⟩ := exists_nat_gt ((-1:ℝ)/z)
    filter_upwards [eventually_ge_atTop N] with n hn
    have b : (n:ℝ)*z ≤ -1 :=
      (div_le_iff_of_neg h).mp (hN.le.trans (Nat.cast_le.mpr hn))
    rw [trim,max_eq_left b,min_eq_right (by norm_num : (-1:ℝ) ≤ 1),abs_of_neg h,mul_neg_one]
  · simp [h]
  · obtain ⟨N,hN⟩ := exists_nat_gt (1/z)
    filter_upwards [eventually_ge_atTop N] with n hn
    have b : 1 ≤ (n:ℝ)*z := (div_le_iff₀ h).mp (hN.le.trans (Nat.cast_le.mpr hn))
    rw [trim,min_eq_left (b.trans (le_max_right _ _)),abs_of_pos h,mul_one]

theorem costByTrials (a : ν ∈ Shift.regularMeasures) (b : ξ ∈ Shift.regularMeasures)
    {c : ℝ} (h : ∀ i, trial ν i - trial ξ i ≤ c) : spliceCost ν ξ ≤ c := by
  have lower (u : C(ℝ,ℝ)) : readTest ν u - readTest ξ u ≤ c := by
    have hc := isClosed_le ((readTestCont ν).sub (readTestCont ξ)) (continuous_const (y:=c))
    exact closure_minimal (s:=range (denseSeq C(ℝ,ℝ))) (by rintro _ ⟨i,rfl⟩; exact h i)
      hc (denseRange_denseSeq C(ℝ,ℝ) u)
  obtain ⟨f,mf,d⟩ := a
  obtain ⟨g,mg,e⟩ := b
  let z := fun x => (f x:ℝ)-g x
  let u : ℕ → C(ℝ,ℝ) := fun n => ⟨fun x => (n:ℝ)*z x,by unfold z; fun_prop⟩
  let H := fun n x => z x * testHeat (u n) x
  let G := fun x => |z x| * heatKernel 128 x
  obtain ⟨i,p⟩ := variationRead mf.measurable mg.measurable d e
  have j (n) := readSub mf.measurable mg.measurable d e (u n)
  have ht : Tendsto (fun n => ∫ x, H n x) atTop (𝓝 (∫ x, G x)) := by
    apply tendsto_integral_of_dominated_convergence G (fun n => (j n).1.aestronglyMeasurable) i
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs]
      unfold G testHeat
      rw [abs_mul,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (heatKernel_nonneg _ _) (trimBound _))
        (abs_nonneg _)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [trimSign (z x)] with n hn
      change |z x| * heatKernel 128 x = z x * (heatKernel 128 x * trim ((n:ℝ)*z x))
      rw [mul_comm (heatKernel _ _),← mul_assoc,hn]
  rw [p]
  exact le_of_tendsto ht (Eventually.of_forall fun n => (j n).2.symm.trans_le (lower (u n)))

theorem trialInjective (a : ν ∈ Shift.regularMeasures) (b : ξ ∈ Shift.regularMeasures)
    (h : trial ν = trial ξ) : ν = ξ := by
  have hc := costByTrials a b (c:=0) (fun _ => by rw [h,sub_self])
  obtain ⟨f,mf,d⟩ := a
  obtain ⟨g,mg,e⟩ := b
  obtain ⟨i,p⟩ := variationRead mf.measurable mg.measurable d e
  have pos (z : ℝ) : 0 ≤ |(f z:ℝ)-g z| * heatKernel 128 z :=
    mul_nonneg (abs_nonneg _) (heatKernel_nonneg _ _)
  have ef := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ pos) i).mp
    (le_antisymm (p.symm.trans_le hc) (integral_nonneg pos))
  apply Subtype.ext
  change (ν : Measure ℝ) = (ξ : Measure ℝ)
  rw [d,e]
  apply withDensity_congr_ae
  filter_upwards [ef] with x hx
  have h1 := (mul_eq_zero.mp hx).resolve_right (heatKernel_pos (by norm_num) _).ne'
  exact congrArg (fun y : ℝ≥0 => (y : ℝ≥0∞)) (NNReal.eq (sub_eq_zero.mp (abs_eq_zero.mp h1)))

end CriticalGeometry
