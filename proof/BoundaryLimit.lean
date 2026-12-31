import TestMartingale

/- Apply the measure construction in the original filtration and return
a preterminal observable. The conditional half-step law remains open. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal CompactlySupported
namespace CriticalGeometry

theorem halfSucc (T : ℝ) (n : ℕ) : halfScale T (n+1) = halfScale T n / 2 := by
  unfold halfScale
  rw [pow_succ, div_div]

theorem halfAnti {T : ℝ} (ht : 0 < T) : Antitone (halfScale T) := by
  intro n k h
  exact div_le_div_of_nonneg_left ht.le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_succ h))

theorem zoomWideMass (ν : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ) :
    wide 128 (zoomState ν h k x) ≤
      1 + (h ^ (-k-1/2) * (ν : Measure ℝ).real univ) * heatKernel 128 0 := by
  let z := zoomState ν h k x
  have hz : 0 ≤ heatMoment z 128 := heatMomentNonneg _ _
  have p : (1+heatMoment z 1)^(-8:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (heatMomentNonneg _ _)) (by norm_num)
  have a : heatMoment z 128 ≤ (z : Measure ℝ).real univ * heatKernel 128 0 := by
    have i := integral_mono_of_nonneg (μ := (z : Measure ℝ))
      (f := heatKernel 128) (ae_of_all _ fun y => heatKernel_nonneg _ _)
      (integrable_const (heatKernel 128 0))
      (ae_of_all _ fun y => heatKernel_le_at_zero (by norm_num) y)
    rwa [integral_const,smul_eq_mul] at i
  have m : (z : Measure ℝ).real univ = h ^ (-k-1/2) * (ν : Measure ℝ).real univ := by
    change (zoomLaw ν h k x univ).toReal = _
    rw [zoomLaw,smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hh.le _)]
    rfl
  rw [← m]
  exact (mul_le_of_le_one_right (show 0 ≤ heatMoment z 128 ^ (1/4:ℝ) by positivity) p).trans
    ((Real.rpow_le_rpow hz (le_add_of_nonneg_left zero_le_one) (by norm_num : (0:ℝ) ≤ 1/4)).trans
      ((Real.rpow_le_self_of_one_le (le_add_of_nonneg_right hz) (by norm_num)).trans
        (add_le_add_right a _)))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α γ k ρ T h x β : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ}

noncomputable def dyadicInfo (F : Filtration ℝ≥0 m) {T : ℝ} (ht : 0 < T) : Filtration ℕ m :=
  ⟨fun n => F (T-halfScale T n).toNNReal,fun _ _ h => F.mono
    (Real.toNNReal_mono (sub_le_sub_left (halfAnti ht h) _)),fun _ => F.le _⟩

theorem dyadicBefore (F : Filtration ℝ≥0 m) (ht : 0 < T) (hb : 0 < β) (hb' : β < 1) :
    (⨆ n, dyadicInfo F ht n) ≤ ⨆ j, preterminal F ht hb hb' j := by
  refine iSup_le fun n => ?_
  have p := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb').const_mul T
  rw [mul_zero] at p
  obtain ⟨j,hj⟩ := (p.eventually (gt_mem_nhds (halfScaleRange ht n).1)).exists
  exact le_iSup_of_le j (F.mono (Real.toNNReal_mono (sub_le_sub_left hj.le T)))

noncomputable def dyadicField (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (k ρ T : ℝ) (n : ℕ) (w : Ω) (x : ℝ) :=
  (halfScale T n)^(-ρ) * atZoom Φ X k (halfScale T n) T x w

theorem measurablePairComp {V : Type*} [MeasurableSpace V] {Y : Ω → V} (my : Measurable Y)
    {f : V → ℝ → ℝ} (mΦ : Measurable (fun p : V × ℝ => f p.1 p.2)) (c : ℝ) :
    Measurable fun p : Ω × ℝ => c * f (Y p.1) p.2 :=
  measurable_const.mul (mΦ.comp ((my.comp measurable_fst).prodMk measurable_snd))

theorem measurableZoomPair {Y : Ω → FiniteMeasure ℝ} (my : Measurable Y)
    (mΦ : Measurable Φ) (k h ρ : ℝ) :
    Measurable fun p : Ω × ℝ => h^(-ρ) * Φ (zoomState (Y p.1) h k p.2) :=
  measurablePairComp my (f := fun ν x => Φ (zoomState ν h k x)) (mΦ.comp (zoomJoint h k)) _

theorem dyadicMeas (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (ht : 0 < T) (k ρ : ℝ) (n : ℕ) :
    Measurable[(dyadicInfo F ht n).prod (inferInstance : MeasurableSpace ℝ)]
      fun p : Ω × ℝ => dyadicField Φ X k ρ T n p.1 p.2 := by
  let Y := X (T-halfScale T n).toNNReal
  have a : Measurable[dyadicInfo F ht n] Y := path.adapted _
  exact @measurableZoomPair Ω (dyadicInfo F ht n) Φ Y a mΦ k (halfScale T n) ρ

omit m in
theorem dyadicNonneg (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (X : Paths.Process Ω) (k ρ : ℝ) (n : ℕ) (w : Ω) (x : ℝ) :
    0 ≤ dyadicField Φ X k ρ T n w x :=
  mul_nonneg (Real.rpow_nonneg (halfScaleRange ht n).1.le _) (dom _).1

omit m in
theorem dyadicFinite (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < T) (X : Paths.Process Ω) (k ρ : ℝ) (w : Ω) (n : ℕ) :
    IsLocallyFiniteMeasure (fieldMeasure (dyadicField Φ X k ρ T) n w) := by
  let h := halfScale T n
  have hh : 0 < h := (halfScaleRange ht n).1
  let ν := X (T-h).toNNReal w
  let C := h^(-ρ) * (1 + (h ^ (-k-1/2) * (ν : Measure ℝ).real univ) * heatKernel 128 0)
  have b (x) : dyadicField Φ X k ρ T n w x ≤ C :=
    mul_le_mul_of_nonneg_left ((dom _).2.trans (zoomWideMass ν hh k x))
      (Real.rpow_nonneg hh.le _)
  refine ⟨fun x => ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith),?_⟩⟩
  rw [fieldMeasure,withDensity_apply _ measurableSet_Icc]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal C)
    (fun y => ENNReal.ofReal_le_ofReal (b y))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top

theorem dyadicStep (half : halfInput P F Φ X k ρ T) (ht : 0 < T) (n : ℕ) (x : ℝ) :
    P[fun w => dyadicField Φ X k ρ T (n+1) w x | dyadicInfo F ht n] =ᵐ[P]
      fun w => dyadicField Φ X k ρ T n w x := by
  let h := halfScale T n
  have hh := halfScaleRange ht n
  unfold dyadicField
  rw [halfSucc]
  refine (condExp_smul ((h/2)^(-ρ)) (atZoom Φ X k (h/2) T x) (F (T-h).toNNReal)).trans ?_
  filter_upwards [half h x hh.1 hh.2] with w hw
  simp only [Pi.smul_apply,smul_eq_mul,hw,← mul_assoc,h,halfNormalize hh.1]


noncomputable def dyadicMoments (P : Measure Ω) (Φ : FiniteMeasure ℝ → ℝ)
    (X : Paths.Process Ω) (k ρ T : ℝ) : Prop :=
  ∀ (n : ℕ) (l r : ℝ), ∃ C : ℝ, ∀ x ∈ Icc l r,
    Integrable (fun w => dyadicField Φ X k ρ T n w x) P ∧
      (∫ w, dyadicField Φ X k ρ T n w x ∂P) ≤ C

variable [IsProbabilityMeasure P]

theorem dyadicMomentsOfProfile (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (pr : profileInput P X k ρ T) : dyadicMoments P Φ X k ρ T := by
  intro n l r
  obtain ⟨M,_,hM⟩ := pr l r
  let d := halfScale T n
  have h := halfScaleRange ht n
  refine ⟨d^(-ρ)*(1+M*d^ρ),fun x hx => ?_⟩
  obtain ⟨i,b⟩ := hM d h.1 h.2 x hx
  have z (w) : atZoom Φ X k d T x w ≤ 1 + atZoom momentWeight X k d T x w := by
    let ν := zoomState (X (T-d).toNNReal w) d k x
    change Φ ν ≤ 1 + momentWeight ν
    nlinarith [squareWeightLe dom ν,sq_nonneg (Φ ν - 1/2)]
  have j := (integrable_const (1:ℝ) (μ := P)).add i
  have i' := j.mono' (observationMeas path mΦ d k T x).aestronglyMeasurable
    (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (show 0 ≤ atZoom Φ X k d T x w from (dom _).1)]
      exact z w)
  have a := integral_mono i' j z
  rw [integral_add' (integrable_const _) i,integral_const,probReal_univ,one_smul] at a
  refine ⟨i'.const_mul (d^(-ρ)),?_⟩
  unfold dyadicField
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (a.trans (add_le_add le_rfl b)) (Real.rpow_nonneg h.1.le _)

theorem dyadicMomentsOfMass (path : Paths.PathData P F α μ X u)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (mass : ∀ n, Integrable
      (fun w => (X (T-halfScale T n).toNNReal w : Measure ℝ).real univ) P)
    (k ρ : ℝ) : dyadicMoments P Φ X k ρ T := by
  intro n l r
  let h := halfScale T n
  have hh : 0 < h := (halfScaleRange ht n).1
  let Z (w : Ω) := h^(-ρ) * (1 + (h ^ (-k-1/2) *
    (X (T-h).toNNReal w : Measure ℝ).real univ) * heatKernel 128 0)
  have j : Integrable Z P := ((integrable_const _).add
    (((mass n).const_mul _).mul_const _)).const_mul _
  refine ⟨∫ w, Z w ∂P,fun x _ => ?_⟩
  have b (w) : dyadicField Φ X k ρ T n w x ≤ Z w :=
    mul_le_mul_of_nonneg_left ((dom _).2.trans (zoomWideMass _ hh k x)) (by positivity)
  have a : Measurable fun w => dyadicField Φ X k ρ T n w x :=
    measurable_const.mul (observationMeas path mΦ h k T x)
  have i := j.mono' a.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (dyadicNonneg dom ht X k ρ n w x)]
    exact b w)
  exact ⟨i,integral_mono i j b⟩

noncomputable def boundaryLimit (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω) (k ρ : ℝ) {T : ℝ} (ht : 0 < T)
    (B : Ω → Measure ℝ) : Prop :=
  Measurable[⨆ n, dyadicInfo F ht n] B ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
    ∀ᵐ w ∂P, realVague (fun n => volume.withDensity (boundarySequence Φ X k ρ T n w)) (B w) ∧
      vagueOn (fun n => volume.withDensity (boundarySequence Φ X k ρ T n w)) (B w)

theorem dyadicLimit (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (mom : dyadicMoments P Φ X k ρ T) (half : halfInput P F Φ X k ρ T) :
    ∃ B, boundaryLimit P F Φ X k ρ ht B := by
  refine martingaleMeasure (f := dyadicField Φ X k ρ T)
    (dyadicMeas path mΦ ht k ρ) (dyadicNonneg dom ht X k ρ) ?_ ?_
    (dyadicStep half ht) (dyadicFinite dom ht X k ρ)
  · intro n x
    obtain ⟨_,b⟩ := mom n x x
    exact (b x ⟨le_rfl,le_rfl⟩).1
  · intro a b
    obtain ⟨C,h⟩ := mom 0 a b
    exact ⟨C,fun x hx => (h x hx).2⟩

/-- Neither covariance decay nor any spectral moment rate is required to
construct the limit once the half-step conditional law is available. -/
theorem boundaryOfMass (path : Paths.PathData P F α μ X u) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) (ht : 0 < T)
    (mass : massInput P μ X) (half : halfInput P F Φ X k ρ T) :
    ∃ B, boundaryLimit P F Φ X k ρ ht B :=
  dyadicLimit path mΦ dom ht (dyadicMomentsOfMass path mΦ dom ht
    (fun n => (mass (T-halfScale T n) (by linarith [(halfScaleRange ht n).2])).1) k ρ) half

end CriticalGeometry
