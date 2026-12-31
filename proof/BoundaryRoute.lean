import LocalComparison
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/- Exploratory deterministic consequences of the open two-centre and
preterminal support estimates. -/
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

theorem rationalNest {x : ℝ} {U : Set ℝ} (h : U ∈ 𝓝 x) :
    ∃ a b c d : ℚ, (a:ℝ) < b ∧ (b:ℝ) < c ∧ (c:ℝ) < d ∧
      x ∈ Ioo (b:ℝ) c ∧ Ioo (a:ℝ) d ⊆ U := by
  obtain ⟨l,r,⟨p,q⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨a,la,ax⟩ := exists_rat_btwn p
  obtain ⟨b,ab,bx⟩ := exists_rat_btwn ax
  obtain ⟨d,xd,dr⟩ := exists_rat_btwn q
  obtain ⟨c,xc,cd⟩ := exists_rat_btwn xd
  exact ⟨a,b,c,d,ab,bx.trans xc,cd,⟨bx,xc⟩,(Ioo_subset_Ioo la.le dr.le).trans sub⟩

theorem nestedSupport (B : Measure ℝ) {Γ : Set ℝ} (closed : IsClosed Γ)
    (pair : ∀ a b c d : ℚ, (a:ℝ) < b → (b:ℝ) < c → (c:ℝ) < d →
      ((Γ ∩ Icc (b:ℝ) c).Nonempty → 0 < B (Ioo (a:ℝ) d)) ∧
      (Γ ∩ Ioo (a:ℝ) d = ∅ → B (Ioo (b:ℝ) c) = 0)) :
    B.support = Γ := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx
    by_contra hn
    obtain ⟨a,b,c,d,ab,bc,cd,hi,sub⟩ :=
      rationalNest (closed.isOpen_compl.mem_nhds (show x ∈ Γᶜ from hn))
    have miss : Γ ∩ Ioo (a:ℝ) d = ∅ := eq_empty_of_forall_notMem fun y hy => sub hy.2 hy.1
    exact (hx _ (isOpen_Ioo.mem_nhds hi)).ne' ((pair a b c d ab bc cd).2 miss)
  · intro hx U hU
    obtain ⟨a,b,c,d,ab,bc,cd,hi,sub⟩ := rationalNest hU
    exact lt_of_lt_of_le ((pair a b c d ab bc cd).1 ⟨x,hx,Ioo_subset_Icc_self hi⟩) (measure_mono sub)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

theorem symmetricPower {D q : ℝ} (hd : 0 ≤ D) (hq : q < 1) :
    IntegrableOn (fun x : ℝ => |x| ^ (-q)) (Icc (-D) D) := by
  have i : IntegrableOn (fun x : ℝ => |x| ^ (-q)) (Icc 0 D) := by
    have t := (intervalIntegrable_iff_integrableOn_Icc_of_le hd).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -q))
    exact t.congr_fun (fun x hx => by simp [abs_of_nonneg hx.1]) measurableSet_Icc
  have j : IntegrableOn (fun x : ℝ => |x| ^ (-q)) (Icc (-D) 0) := by
    have v := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => |x| ^ (-q))).mp
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hd).mpr i)
    rw [neg_zero] at v
    simpa only [abs_neg] using (intervalIntegrable_iff_integrableOn_Icc_of_le
      (neg_nonpos.mpr hd)).mp v.symm
  simpa only [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hd) hd] using j.union i

theorem squarePower (a b : ℝ) {q : ℝ} (hq : q < 1) :
    Integrable (fun z : ℝ × ℝ => |z.1-z.2| ^ (-q))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
  let D := |b-a|
  let f (t : ℝ) := (Icc (-D) D).indicator (fun z : ℝ => |z| ^ (-q)) t
  have i : Integrable f := (symmetricPower (abs_nonneg _) hq).integrable_indicator measurableSet_Icc
  have m : Measurable (fun z : ℝ × ℝ => f (z.1+ -z.2)) := by
    unfold f
    exact (Measurable.indicator (by fun_prop : Measurable (fun z : ℝ => |z| ^ (-q)))
      measurableSet_Icc).comp (by fun_prop)
  have t : Integrable (fun z : ℝ × ℝ => f (z.1+ -z.2))
      (volume.prod (volume.restrict (Icc a b))) := by
    apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun y => i.comp_add_right (-y)
    · simp_rw [integral_add_right_eq_self (fun z => ‖f z‖)]
      exact integrable_const _
  refine (t.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with z hx hy
  have sub : z.1 + -z.2 ∈ Icc (-D) D := by
    unfold D
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,le_abs_self (b-a)]
  unfold f
  rw [indicator_of_mem sub,sub_eq_add_neg]

theorem twoCentreKernel {h ρ s C r : ℝ} (hr : 0 < r) (hp : 0 < ρ) (hc : 0 ≤ C) :
    r ^ (-s) * (C * (min (max h (r^2)) 1) ^ (-ρ)) ≤
      C * (r ^ (-s) + r ^ (-(s+2*ρ))) := by
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  rcases le_total (max h (r^2)) 1 with h1 | h1
  · rw [min_eq_left h1]
    have b := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) (le_max_right h (r^2))
      (neg_nonpos.mpr hp.le)
    refine le_trans (mul_le_mul_of_nonneg_left b (Real.rpow_nonneg hr.le (-s))) ?_
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le, ← Real.rpow_add hr,
      show -s + 2 * -ρ = -(s+2*ρ) by ring]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hr.le _)
  · rw [min_eq_right h1,Real.one_rpow,mul_one]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)

noncomputable def compactSquare (a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))

theorem squareOffDiagonal (a b : ℝ) :
    ∀ᵐ z ∂compactSquare a b, z.1 ∈ Icc a b ∧ z.2 ∈ Icc a b ∧ z.1 ≠ z.2 := by
  unfold compactSquare
  have neq : ∀ᵐ z ∂(volume.restrict (Icc a b)).prod (volume.restrict (Icc a b)), z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    refine ae_of_all _ fun x => ae_restrict_of_ae ?_
    simp [ae_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc),neq] with z hx hy hn
  exact ⟨hx,hy,hn⟩

noncomputable def approxEnergy (a b s : ℝ) (D : Ω → ℝ → ℝ≥0∞) (w : Ω) : ℝ≥0∞ :=
  ∫⁻ z, (edist z.1 z.2 ^ s)⁻¹ * (D w z.1 * D w z.2) ∂compactSquare a b

theorem energyIntegrandMeas (s : ℝ) {D : Ω → ℝ → ℝ≥0∞}
    (mD : Measurable (fun p : Ω × ℝ => D p.1 p.2)) :
    Measurable (fun p : Ω × (ℝ × ℝ) =>
      (edist p.2.1 p.2.2 ^ s)⁻¹ * (D p.1 p.2.1 * D p.1 p.2.2)) := by
  refine Measurable.mul ?_ (Measurable.mul ?_ ?_)
  · exact (((measurable_fst.comp measurable_snd).edist
      (measurable_snd.comp measurable_snd)).pow_const s).inv
  · exact mD.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · exact mD.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

theorem expectedEnergy [IsProbabilityMeasure P] {a b h ρ s C : ℝ}
    (hp : 0 < ρ) (hc : 0 ≤ C)
    {D : Ω → ℝ → ℝ≥0∞} (mD : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (moment : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≠ y →
      (∫⁻ w, D w x * D w y ∂P) ≤ ENNReal.ofReal (C * (min (max h (|x-y|^2)) 1) ^ (-ρ))) :
    (∫⁻ w, approxEnergy a b s D w ∂P) ≤
      ∫⁻ z, ENNReal.ofReal (C * (|z.1-z.2| ^ (-s) + |z.1-z.2| ^ (-(s+2*ρ))))
        ∂compactSquare a b := by
  have : IsFiniteMeasure (compactSquare a b) := by unfold compactSquare; infer_instance
  unfold approxEnergy
  rw [lintegral_lintegral_swap (energyIntegrandMeas s mD).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [squareOffDiagonal a b] with z hz
  have ms (x : ℝ) : Measurable (fun w => D w x) :=
    mD.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_const_mul (f := fun w => D w z.1 * D w z.2) _ ((ms _).mul (ms _))]
  refine le_trans (mul_le_mul_right (moment _ hz.1 _ hz.2.1 hz.2.2) _) ?_
  have r := abs_pos.mpr (sub_ne_zero.mpr hz.2.2)
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_pos r,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos r _), ← Real.rpow_neg r.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg r.le _)]
  exact ENNReal.ofReal_le_ofReal (twoCentreKernel r hp hc)

theorem finiteMajorant (a b : ℝ) {ρ s C : ℝ} (hp : 0 < ρ) (hc : 0 ≤ C)
    (hs : s < 1-2*ρ) :
    (∫⁻ z, ENNReal.ofReal (C * (|z.1-z.2| ^ (-s) + |z.1-z.2| ^ (-(s+2*ρ))))
      ∂compactSquare a b) < ∞ := by
  have i := ((squarePower a b (show s < 1 by linarith)).add
    (squarePower a b (show s+2*ρ < 1 by linarith))).const_mul C
  refine lt_of_eq_of_lt (ofReal_integral_eq_lintegral_ofReal i ?_).symm ENNReal.ofReal_lt_top
  exact ae_of_all _ fun z => mul_nonneg hc (add_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))

theorem squareNormalize (ν : FiniteMeasure ℝ) :
    ν.prod ν = (ν.mass * ν.mass) • (ν.normalize.prod ν.normalize).toFiniteMeasure := by
  have h (a : ℝ≥0) (μ : FiniteMeasure ℝ) :
      (a • μ).prod (a • μ) = (a * a) • μ.prod μ := by
    apply FiniteMeasure.toMeasure_injective
    simp only [FiniteMeasure.toMeasure_prod,FiniteMeasure.toMeasure_smul,Measure.prod_smul_left,
      Measure.prod_smul_right,mul_smul]
  conv => lhs; rw [ν.self_eq_mass_smul_normalize]
  exact h _ _

theorem squareWeak {ν : FiniteMeasure ℝ} {νn : ℕ → FiniteMeasure ℝ}
    (nz : ν ≠ 0) (lim : Tendsto νn atTop (𝓝 ν)) :
    Tendsto (fun n => (νn n).prod (νn n)) atTop (𝓝 (ν.prod ν)) := by
  have t := FiniteMeasure.tendsto_normalize_of_tendsto lim nz
  have u : Tendsto (fun n => ((νn n).normalize.prod (νn n).normalize).toFiniteMeasure)
      atTop (𝓝 (ν.normalize.prod ν.normalize).toFiniteMeasure) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
      (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (t.prodMk_nhds t))
  apply FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mpr
  intro f
  simp_rw [squareNormalize,FiniteMeasure.smul_testAgainstNN_apply,smul_eq_mul]
  exact (lim.mass.mul lim.mass).mul
    (FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto.mp u f)

theorem boundedTrunc {f : ℝ × ℝ → ℝ≥0∞} (cf : Continuous f) (n : ℕ) :
    ∃ g : BoundedContinuousFunction (ℝ × ℝ) ℝ≥0, ∀ z, (g z : ℝ≥0∞) = f z ⊓ (n:ℝ≥0∞) := by
  let g (z : ℝ × ℝ) := f z ⊓ (n:ℝ≥0∞)
  have c : Continuous g := cf.inf continuous_const
  have b (z) : g z < ∞ := lt_of_le_of_lt inf_le_right (by finiteness)
  have cont : Continuous (fun z => (g z).toNNReal) :=
    continuous_iff_continuousAt.mpr fun z =>
      (ENNReal.tendsto_toNNReal (b z).ne).comp (c.tendsto z)
  have bound (z) : ((g z).toNNReal : ℝ) ≤ n := by
    rw [ENNReal.coe_toNNReal_eq_toReal]
    simpa using ENNReal.toReal_mono (by finiteness : (n:ℝ≥0∞) ≠ ∞)
      (show g z ≤ n from inf_le_right)
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨_,cont⟩ n ?_, fun z => ENNReal.coe_toNNReal (b z).ne⟩
  intro z w
  change dist (g z).toNNReal (g w).toNNReal ≤ (n:ℝ)
  rw [NNReal.dist_eq, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (by positivity)).trans (bound z),
    (sub_le_self _ (by positivity)).trans (bound w)⟩

theorem lowerSquare {f : ℝ × ℝ → ℝ≥0∞} (cf : Continuous f)
    {ν : FiniteMeasure ℝ} {νn : ℕ → FiniteMeasure ℝ} (lim : Tendsto νn atTop (𝓝 ν)) :
    ∫⁻ z, f z ∂(ν.prod ν : Measure (ℝ × ℝ)) ≤
      liminf (fun n => ∫⁻ z, f z ∂((νn n).prod (νn n) : Measure (ℝ × ℝ))) atTop := by
  by_cases nz : ν = 0
  · simp [nz]
  have t := squareWeak nz lim
  let g (n : ℕ) (z : ℝ × ℝ) := f z ⊓ (n:ℝ≥0∞)
  have sup : f = fun z => ⨆ n, g n z := by
    ext z
    simp [g,← inf_iSup_eq,ENNReal.iSup_natCast]
  have mon : Monotone g := fun _ _ h z => inf_le_inf_left _ (Nat.cast_le.mpr h)
  conv => lhs; rw [sup]; simp only [lintegral_iSup (f := g) (fun _ => cf.measurable.inf measurable_const) mon]
  apply iSup_le
  intro n
  obtain ⟨k,hk⟩ := boundedTrunc cf n
  have v := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp t k
  simp_rw [hk] at v
  refine le_trans (le_of_eq v.liminf_eq.symm) (liminf_le_liminf (Eventually.of_forall fun i => ?_))
  exact lintegral_mono fun z => inf_le_left

/-- Vague convergence tested against nonnegative continuous functions
vanishing outside a compact interval. -/
noncomputable def vagueOn (μn : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ (f : ℝ → ℝ≥0), Continuous f → ∀ a b : ℝ, (∀ x ∉ Icc a b, f x = 0) →
    Tendsto (fun n => ∫⁻ x, (f x : ℝ≥0∞) ∂μn n) atTop (𝓝 (∫⁻ x, (f x : ℝ≥0∞) ∂μ))

theorem cutoffExists (a b : ℝ) {l r : ℝ} (hl : l < a) (hr : b < r) :
    ∃ f : ℝ → ℝ≥0, Continuous f ∧ (∀ x ∈ Icc a b, f x = 1) ∧
      (∀ x, f x ≤ 1) ∧ (∀ x ∉ Icc l r, f x = 0) := by
  let f (x : ℝ) := (min (1:ℝ) (min ((x-l)/(a-l)) ((r-x)/(r-b)))).toNNReal
  refine ⟨f, by unfold f; fun_prop, ?_, ?_, ?_⟩
  · intro x hx
    have h : 1 ≤ min ((x-l)/(a-l)) ((r-x)/(r-b)) :=
      le_min ((one_le_div (sub_pos.mpr hl)).mpr (by linarith [hx.1]))
        ((one_le_div (sub_pos.mpr hr)).mpr (by linarith [hx.2]))
    simp [f,min_eq_left h]
  · intro x
    simpa only [Real.toNNReal_one] using Real.toNNReal_mono
      (min_le_left (1:ℝ) (min ((x-l)/(a-l)) ((r-x)/(r-b))))
  intro x hx
  apply Real.toNNReal_of_nonpos
  refine le_trans (min_le_right _ _) ?_
  by_cases y : l ≤ x
  · have z : r < x := lt_of_not_ge fun z => hx ⟨y,z⟩
    exact (min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr z.le) (sub_nonneg.mpr hr.le))
  exact (min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp y).le) (sub_nonneg.mpr hl.le))

theorem cutoffWeak {μn : ℕ → Measure ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [∀ n, IsLocallyFiniteMeasure (μn n)] (lim : vagueOn μn μ)
    {a b l r : ℝ} (hl : l < a) (hr : b < r) :
    ∃ (ν : FiniteMeasure ℝ) (νn : ℕ → FiniteMeasure ℝ),
      μ.restrict (Icc a b) ≤ (ν : Measure ℝ) ∧
      (∀ n, (νn n : Measure ℝ) ≤ (μn n).restrict (Icc l r)) ∧ Tendsto νn atTop (𝓝 ν) := by
  obtain ⟨f,c,p,q,u⟩ := cutoffExists a b hl hr
  let d := fun x => (f x : ℝ≥0∞)
  have lo : μ.restrict (Icc a b) ≤ μ.withDensity d := by
    rw [← withDensity_indicator_one measurableSet_Icc]
    apply withDensity_mono
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Icc a b
    · simp [indicator_of_mem hx,d,p x hx]
    simp [indicator_of_notMem hx]
  have up (κ : Measure ℝ) : κ.withDensity d ≤ κ.restrict (Icc l r) := by
    rw [← withDensity_indicator_one measurableSet_Icc]
    apply withDensity_mono
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Icc l r
    · simpa [indicator_of_mem hx,d] using q x
    simp [indicator_of_notMem hx,d,u x hx]
  let g (κ : Measure ℝ) [IsLocallyFiniteMeasure κ] : FiniteMeasure ℝ :=
    have : IsFiniteMeasure (κ.restrict (Icc l r)) := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
    ⟨κ.withDensity d, isFiniteMeasure_of_le _ (up κ)⟩
  refine ⟨g μ,fun n => g (μn n),lo,fun n => up (μn n),?_⟩
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro φ
  have h := lim (fun x => f x * φ x) (c.mul φ.continuous) l r
    (fun x hx => by simp [u x hx])
  have eq (κ : Measure ℝ) [IsLocallyFiniteMeasure κ] :
      (∫⁻ x, (φ x : ℝ≥0∞) ∂(g κ : Measure ℝ)) =
      ∫⁻ x, ((f x * φ x : ℝ≥0) : ℝ≥0∞) ∂κ := by
    change (∫⁻ x, (φ x : ℝ≥0∞) ∂κ.withDensity d) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ c.measurable.coe_nnreal_ennreal
      φ.continuous.measurable.coe_nnreal_ennreal]
    simp
  simp_rw [eq]
  exact h

theorem energyTransfer (a b s : ℝ) {D : ℕ → ℝ → ℝ≥0∞}
    (mD : ∀ n, Measurable (D n)) {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [∀ n, IsLocallyFiniteMeasure (volume.withDensity (D n))]
    (lim : vagueOn (fun n => volume.withDensity (D n)) μ) :
    (∫⁻ x in Icc a b, ∫⁻ y in Icc a b, (edist x y ^ s)⁻¹ ∂μ ∂μ) ≤
      liminf (fun n => ∫⁻ z, (edist z.1 z.2 ^ s)⁻¹ * (D n z.1 * D n z.2)
        ∂compactSquare (a-1) (b+1)) atTop := by
  obtain ⟨ν,νn,lo,up,t⟩ := cutoffWeak lim (show a-1 < a by linarith) (show b < b+1 by linarith)
  let f (z : ℝ × ℝ) := (edist z.1 z.2 ^ s)⁻¹
  have c : Continuous f :=
    (ENNReal.continuous_rpow_const.comp (continuous_fst.edist continuous_snd)).inv
  have : IsFiniteMeasure (μ.restrict (Icc a b)) := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  rw [← lintegral_prod f c.measurable.aemeasurable]
  refine le_trans (lintegral_mono' (Measure.prod_mono lo lo) le_rfl) ?_
  refine le_trans (lowerSquare c t) (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  have u := up n
  rw [restrict_withDensity measurableSet_Icc] at u
  refine le_trans (lintegral_mono' (Measure.prod_mono u u) le_rfl) ?_
  rw [prod_withDensity (mD n) (mD n),lintegral_withDensity_eq_lintegral_mul _ (f := fun z : ℝ × ℝ => D n z.1 * D n z.2)
    (((mD n).comp measurable_fst).mul ((mD n).comp measurable_snd)) c.measurable]
  exact le_of_eq (lintegral_congr fun z => mul_comm _ _)

theorem finiteEnergy [IsProbabilityMeasure P] {ρ s : ℝ} (hp : 0 < ρ) (hs : s < 1-2*ρ)
    {D : ℕ → Ω → ℝ → ℝ≥0∞} (mD : ∀ n, Measurable (fun p : Ω × ℝ => D n p.1 p.2))
    {B : Ω → Measure ℝ}
    (vague : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      (∀ n, IsLocallyFiniteMeasure (volume.withDensity (D n w))) ∧
      vagueOn (fun n => volume.withDensity (D n w)) (B w))
    {h : ℕ → ℝ}
    (two : ∀ l r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≠ y →
      (∫⁻ w, D n w x * D n w y ∂P) ≤ ENNReal.ofReal (C * (min (max (h n) (|x-y|^2)) 1) ^ (-ρ)))
    (a b : ℝ) :
    ∀ᵐ w ∂P, (∫⁻ x in Icc a b, ∫⁻ y in Icc a b, (edist x y ^ s)⁻¹ ∂B w ∂B w) < ∞ := by
  obtain ⟨C,hc,m⟩ := two (a-1) (b+1)
  have : IsFiniteMeasure (compactSquare (a-1) (b+1)) := by unfold compactSquare; infer_instance
  have me (n) : Measurable (approxEnergy (a-1) (b+1) s (D n)) :=
    (energyIntegrandMeas s (mD n)).lintegral_prod_right'
  have i := lt_of_le_of_lt ((lintegral_liminf_le (u := atTop) me).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n =>
      expectedEnergy (s := s) hp hc (mD n) (m n)).frequently))
    (finiteMajorant (a-1) (b+1) hp hc hs)
  filter_upwards [ae_lt_top (Measurable.liminf me) i.ne,vague] with w fw v
  obtain ⟨lb,ld,t⟩ := v
  exact lt_of_le_of_lt (energyTransfer a b s (D := fun n => D n w)
    (fun n => (mD n).comp (measurable_const.prodMk measurable_id)) t) fw


/-- During levels [n,2n] the hit without a qualifying box has summable probability.
The conditional lower bound is needed only on individual qualifying events. -/
noncomputable def visitInput (P : Measure Ω) (G : Filtration ℕ m) (hit mass : Set Ω) : Prop :=
  AEStronglyMeasurable[⨆ n, G n] (mass.indicator (fun _ => (1:ℝ))) P ∧
  ∃ (K : ℕ → Set Ω) (δ : ℝ), 0 < δ ∧
    (∑' n, P {w | w ∈ hit ∧ ∀ j, n ≤ j → j ≤ 2*n → w ∉ K j}) ≠ ∞ ∧
    ∀ j, ∀ᵐ w ∂P, w ∈ K j → δ ≤ P[mass.indicator (fun _ => (1:ℝ)) | G j] w

theorem hitByVisits [IsProbabilityMeasure P] {G : Filtration ℕ m} {hit mass : Set Ω}
    (mE : MeasurableSet mass) (visit : visitInput P G hit mass) :
    ∀ᵐ w ∂P, w ∈ hit → w ∈ mass := by
  obtain ⟨pre,K,δ,p,bad,lower⟩ := visit
  let q := mass.indicator (fun _ => (1:ℝ))
  have iq : Integrable q P := (integrable_const _).indicator mE
  have eq := condExp_of_aestronglyMeasurable' (iSup_le (fun n => G.le n)) pre iq
  filter_upwards [ae_eventually_notMem bad,ae_all_iff.mpr lower,
    tendsto_ae_condExp (μ := P) (ℱ := G) q,eq] with w good l t e h
  have freq : ∃ᶠ j in atTop, δ ≤ P[q | G j] w := by
    apply frequently_atTop.mpr
    intro n
    obtain ⟨i,gi,hi⟩ := (good.and (eventually_ge_atTop n)).exists
    by_contra hn
    exact gi ⟨h,fun j ij _ hj => hn ⟨j,hi.trans ij,l j hj⟩⟩
  have pos : δ ≤ q w := (ge_of_tendsto_of_frequently t freq).trans e.le
  by_contra hn
  exact p.not_ge (by simpa [q,indicator_of_notMem hn] using pos)

theorem vagueMass {μn : ℕ → Measure ℝ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [∀ n, IsLocallyFiniteMeasure (μn n)] (lim : vagueOn μn μ)
    {a b l r : ℝ} (hl : l < a) (hr : b < r) :
    μ (Ioo a b) ≤ liminf (fun n => μn n (Icc l r)) atTop := by
  obtain ⟨ν,νn,lo,up,t⟩ := cutoffWeak lim hl hr
  have tm : Tendsto (fun n => (νn n : Measure ℝ) univ) atTop (𝓝 ((ν : Measure ℝ) univ)) := by
    simpa only [Function.comp_def,FiniteMeasure.ennreal_mass] using
      (ENNReal.continuous_coe.tendsto ν.mass).comp t.mass
  refine le_trans (measure_mono Ioo_subset_Icc_self) ?_
  have h := lo univ
  rw [Measure.restrict_apply_univ] at h
  refine h.trans (tm.liminf_eq.symm.le.trans
    (liminf_le_liminf (Eventually.of_forall fun n => ?_)))
  simpa only [Measure.restrict_apply_univ] using up n univ

/-- The remaining miss estimate is only on the approximating densities.
The exceptional scales may depend on both the outcome and the tail cutoff. -/
noncomputable def tailInput (P : Measure Ω) (D : ℕ → Ω → ℝ → ℝ≥0∞)
    (miss : Set Ω) (a b : ℝ) : Prop :=
  ∃ (l r : ℝ) (W : ℕ → Ω → ℝ≥0∞) (e : ℕ → ℝ≥0∞) (M : ℝ≥0∞),
    l < a ∧ b < r ∧ M ≠ ∞ ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ n, Measurable (W n) ∧ (∫⁻ w, W n w ∂P) ≤ M) ∧
    ∀ L, ∀ᵐ w ∂P.restrict miss, ∀ᶠ n in atTop,
      (∫⁻ x in Icc l r, D n w x) ≤ e L * W n w

theorem missFromTail {D : ℕ → Ω → ℝ → ℝ≥0∞} {B : Ω → Measure ℝ}
    (vague : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      (∀ n, IsLocallyFiniteMeasure (volume.withDensity (D n w))) ∧
      vagueOn (fun n => volume.withDensity (D n w)) (B w))
    (mB : Measurable B) {miss : Set Ω} {a b : ℝ} (tail : tailInput P D miss a b) :
    ∀ᵐ w ∂P, w ∈ miss → B w (Ioo a b) = 0 := by
  obtain ⟨l,r,W,e,M,hl,hr,fin,et,bnd,loss⟩ := tail
  have meas : Measurable (fun w => B w (Ioo a b)) :=
    (Measure.measurable_coe measurableSet_Ioo).comp mB
  apply (ae_restrict_iff (measurableSet_eq_fun meas measurable_const)).mp
  apply (lintegral_eq_zero_iff meas).mp
  have t := ENNReal.Tendsto.mul_const et (.inr fin)
  rw [zero_mul] at t
  refine le_antisymm (ge_of_tendsto t (Eventually.of_forall fun L => ?_)) bot_le
  have mW (n) : Measurable (fun w => e L * W n w) := measurable_const.mul (bnd n).1
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) mW).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently))
  · filter_upwards [ae_restrict_of_ae vague,loss L] with w v d
    obtain ⟨lb,ld,vw⟩ := v
    refine (vagueMass vw hl hr).trans (liminf_le_liminf ?_)
    filter_upwards [d] with n hn
    rwa [withDensity_apply _ measurableSet_Icc]
  · rw [lintegral_const_mul _ (bnd n).1]
    exact mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (bnd n).2) _

noncomputable def supportInput (P : Measure Ω) (G : Filtration ℕ m) (Γ : Ω → Set ℝ)
    (B : Ω → Measure ℝ) (D : ℕ → Ω → ℝ → ℝ≥0∞) : Prop :=
  ∀ a b c d : ℚ, (a:ℝ) < b → (b:ℝ) < c → (c:ℝ) < d →
    visitInput P G {w | (Γ w ∩ Icc (b:ℝ) c).Nonempty} {w | 0 < B w (Ioo (a:ℝ) d)} ∧
    tailInput P D {w | Γ w ∩ Ioo (a:ℝ) d = ∅} b c

theorem supportFromMoments [IsProbabilityMeasure P] {G : Filtration ℕ m}
    {Γ : Ω → Set ℝ} {B : Ω → Measure ℝ} {D : ℕ → Ω → ℝ → ℝ≥0∞}
    (mB : Measurable B) (closed : ∀ w, IsClosed (Γ w))
    (vague : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      (∀ n, IsLocallyFiniteMeasure (volume.withDensity (D n w))) ∧
      vagueOn (fun n => volume.withDensity (D n w)) (B w))
    (input : supportInput P G Γ B D) : ∀ᵐ w ∂P, (B w).support = Γ w := by
  have each (a b c d : ℚ) : ∀ᵐ w ∂P, (a:ℝ) < b → (b:ℝ) < c → (c:ℝ) < d →
      ((Γ w ∩ Icc (b:ℝ) c).Nonempty → 0 < B w (Ioo (a:ℝ) d)) ∧
      (Γ w ∩ Ioo (a:ℝ) d = ∅ → B w (Ioo (b:ℝ) c) = 0) := by
    by_cases ineq : (a:ℝ) < b ∧ (b:ℝ) < c ∧ (c:ℝ) < d
    · obtain ⟨v,t⟩ := input a b c d ineq.1 ineq.2.1 ineq.2.2
      have mE := measurableSet_lt (measurable_const (a := (0:ℝ≥0∞)))
        ((Measure.measurable_coe (measurableSet_Ioo (a := (a:ℝ)) (b := (d:ℝ)))).comp mB)
      filter_upwards [hitByVisits mE v,missFromTail vague mB t] with w h j _ _ _
      exact ⟨h,j⟩
    · exact ae_of_all _ fun _ ab bc cd => (ineq ⟨ab,bc,cd⟩).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun d => each a b c d] with w hw
  exact nestedSupport (B w) (closed w) hw

noncomputable def boundaryDensity (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (k ρ T h : ℝ) (w : Ω) (x : ℝ) :=
  ENNReal.ofReal (h ^ (-ρ) * atZoom Φ X k h T x w)

noncomputable def halfScale (T : ℝ) (n : ℕ) : ℝ := T / 2^(n+1)

theorem halfScaleRange {T : ℝ} (ht : 0 < T) (n : ℕ) : 0 < halfScale T n ∧ halfScale T n ≤ T/2 := by
  unfold halfScale
  refine ⟨by positivity, div_le_div_of_nonneg_left ht.le (by norm_num) ?_⟩
  simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ n+1 by omega)

theorem densityMeas {F : Filtration ℝ≥0 m} {α : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} (path : Paths.PathData P F α μ X u)
    {Φ : FiniteMeasure ℝ → ℝ} (mΦ : Measurable Φ) (k ρ T h : ℝ) :
    Measurable (fun p : Ω × ℝ => boundaryDensity Φ X k ρ T h p.1 p.2) := by
  have mx : Measurable (fun w => X (T-h).toNNReal w) := path.adapted.measurable
  exact (measurable_const.mul (mΦ.comp ((zoomJoint h k).comp
    ((mx.comp measurable_fst).prodMk measurable_snd)))).ennreal_ofReal

noncomputable def twoCentreInput (P : Measure Ω) (Φ : FiniteMeasure ℝ → ℝ)
    (X : Paths.Process Ω) (k ρ T : ℝ) : Prop :=
  ∀ l r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ T/2 →
    ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≠ y →
      (∫⁻ w, boundaryDensity Φ X k ρ T h w x * boundaryDensity Φ X k ρ T h w y ∂P) ≤
        ENNReal.ofReal (C * (min (max h (|x-y|^2)) 1) ^ (-ρ))

theorem massSquare {D : Ω → ℝ → ℝ≥0∞}
    (mD : Measurable (fun p : Ω × ℝ => D p.1 p.2)) (a b : ℝ) (w : Ω) :
    approxEnergy a b 0 D w =
      volume.withDensity (D w) (Icc a b) * volume.withDensity (D w) (Icc a b) := by
  have md : Measurable (D w) := mD.comp (measurable_const.prodMk measurable_id)
  let m := (volume.restrict (Icc a b)).withDensity (D w)
  have e : volume.withDensity (D w) (Icc a b) = m univ := by
    rw [← Measure.restrict_apply_univ,restrict_withDensity measurableSet_Icc]
  rw [e,← Measure.prod_prod,univ_prod_univ,← lintegral_one]
  unfold m
  rw [prod_withDensity md md,lintegral_withDensity_eq_lintegral_mul _
    (f := fun z : ℝ × ℝ => D w z.1 * D w z.2)
    ((md.comp measurable_fst).mul (md.comp measurable_snd)) measurable_const]
  simp [approxEnergy,compactSquare]

theorem localFiniteApprox [IsProbabilityMeasure P] {ρ : ℝ} (hp : 0 < ρ) (hu : ρ < 1/2)
    {D : ℕ → Ω → ℝ → ℝ≥0∞} (mD : ∀ n, Measurable (fun p : Ω × ℝ => D n p.1 p.2))
    {h : ℕ → ℝ}
    (two : ∀ l r : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≠ y →
      (∫⁻ w, D n w x * D n w y ∂P) ≤ ENNReal.ofReal (C * (min (max (h n) (|x-y|^2)) 1) ^ (-ρ))) :
    ∀ᵐ w ∂P, ∀ n, IsLocallyFiniteMeasure (volume.withDensity (D n w)) := by
  have each (n N : ℕ) :
      ∀ᵐ w ∂P, volume.withDensity (D n w) (Icc (-(N:ℝ)) N) < ∞ := by
    obtain ⟨C,hc,m⟩ := two (-N) N
    have : IsFiniteMeasure (compactSquare (-N) N) := by unfold compactSquare; infer_instance
    have i := lt_of_le_of_lt (expectedEnergy (s := 0) hp hc (mD n) (m n))
      (finiteMajorant (-N) N hp hc (by linarith))
    have me : Measurable (approxEnergy (-N) N 0 (D n)) :=
      (energyIntegrandMeas 0 (mD n)).lintegral_prod_right'
    filter_upwards [ae_lt_top me i.ne] with w hw
    rw [massSquare (mD n), ENNReal.mul_lt_top_iff] at hw
    rcases hw with ⟨h,_⟩ | h | h
    · exact h
    · rw [h]; exact ENNReal.zero_lt_top
    rw [h]; exact ENNReal.zero_lt_top
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr fun N => each n N] with w hw n
  refine ⟨fun x => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt |x|
  obtain ⟨h1,h2⟩ := abs_lt.mp hN
  exact ⟨_, Icc_mem_nhds h1 h2, hw n N⟩

noncomputable def preterminal (F : Filtration ℝ≥0 m) {T β : ℝ}
    (ht : 0 < T) (hb : 0 < β) (hb' : β < 1) : Filtration ℕ m :=
  ⟨fun n => F (T-T*β^n).toNNReal,
    fun _ _ h => F.mono (Real.toNNReal_mono (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb'.le h) ht.le) _)),
    fun _ => F.le _⟩

noncomputable def boundarySequence (Φ : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (k ρ T : ℝ) (n : ℕ) :=
  boundaryDensity Φ X k ρ T (halfScale T n)

/-- For the original path and scaling, full simultaneous open-set and version
quantifiers. No assumption on the support or energy of B is made here. -/
theorem fixedFromCentres [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (path : Paths.PathData P F α μ X u) {Φ : FiniteMeasure ℝ → ℝ} (mΦ : Measurable Φ)
    {T ρ C β : ℝ} (ht : 0 < T) (hr : 0 < ρ) (hr' : ρ < 1/2) (hc : 0 ≤ C)
    (hb : 0 < β) (hb' : β < 1)
    (two : twoCentreInput P Φ X (SHEClosed.Joint.scaling α γ) ρ T)
    (B : Ω → Measure ℝ) (mB : Measurable B)
    (vague : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      vagueOn (fun n => volume.withDensity
        (boundarySequence Φ X (SHEClosed.Joint.scaling α γ) ρ T n w)) (B w))
    (geometry : ∀ v : Ω → ℝ → ℝ≥0,
      Measurable (fun z : Ω × ℝ => v z.1 z.2) → (∀ o, Continuous (v o)) →
      (∀ᵐ o ∂P, (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure (v o)) →
      (∀ x r : ℝ, 0 < r → r ≤ Real.sqrt T →
        P.real {o | (frontier {y | (v o y : ℝ) = 0} ∩ Ioo (x-r) (x+r)).Nonempty} ≤
          C * r ^ (2*ρ)) ∧
      supportInput P (preterminal F ht hb hb') (fun w => frontier {y | (v w y : ℝ) = 0})
        B (boundarySequence Φ X (SHEClosed.Joint.scaling α γ) ρ T)) :
    ∀ᵐ o ∂P, (∃ z : ℝ → ℝ≥0, Continuous z ∧
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z) ∧
      ∀ z : ℝ → ℝ≥0, Continuous z →
      (X T.toNNReal o : Measure ℝ) = Paths.densityMeasure z →
      ∀ I : Set ℝ, IsOpen I → (frontier {y | (z y : ℝ) = 0} ∩ I).Nonempty →
        dimH (frontier {y | (z y : ℝ) = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  let D := boundarySequence Φ X (SHEClosed.Joint.scaling α γ) ρ T
  have md (n) : Measurable (fun p : Ω × ℝ => D n p.1 p.2) :=
    densityMeas path mΦ _ _ _ _
  have moment : ∀ l r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≠ y →
      (∫⁻ w, D n w x * D n w y ∂P) ≤ ENNReal.ofReal
        (A * (min (max (halfScale T n) (|x-y|^2)) 1) ^ (-ρ)) := by
    intro l r
    obtain ⟨A,ha,h⟩ := two l r
    exact ⟨A,ha,fun n => h _ (halfScaleRange ht n).1 (halfScaleRange ht n).2⟩
  have lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      (∀ n, IsLocallyFiniteMeasure (volume.withDensity (D n w))) ∧
      vagueOn (fun n => volume.withDensity (D n w)) (B w) := by
    filter_upwards [vague,localFiniteApprox hr hr' md moment] with w v f
    exact ⟨v.1,f,v.2⟩
  refine fixedBoundary path ht hr hr' (mul_nonneg hc (Real.rpow_nonneg ht.le ρ))
    (fun _ => 1) (fun _ => le_rfl) ?_
  intro v mv cv ev
  obtain ⟨hit,loc⟩ := geometry v mv cv ev
  refine ⟨?_,B,mB,?_,fun s _ h => finiteEnergy hr h md lim moment⟩
  · intro x r rp up
    refine (hit x r rp up).trans_eq ?_
    rw [Real.div_rpow (sq_nonneg _) ht.le,Real.rpow_mul rp.le,Real.rpow_two,mul_one]
    have pos := Real.rpow_pos_of_pos ht ρ
    field_simp
  filter_upwards [vague,supportFromMoments mB (fun _ => isClosed_frontier) lim loc] with w vw e
  exact ⟨vw.1,e⟩

end CriticalGeometry
