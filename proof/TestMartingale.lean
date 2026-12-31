import RieszLimit

/- Spatial integration and a common measurable limit for nonnegative
section martingales. No jointly measurable conditional versions are assumed. -/
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal CompactlySupported
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {G : Filtration ℕ m}
  {f : ℕ → Ω → ℝ → ℝ}

noncomputable def testPair (g : C_c(ℝ, ℝ)) (v : Ω → ℝ → ℝ) (w : Ω) :=
  ∫ x, g x * v w x

theorem testPairMeas (g : C_c(ℝ, ℝ)) {v : Ω → ℝ → ℝ}
    (mv : Measurable fun p : Ω × ℝ => v p.1 p.2) :
    StronglyMeasurable (testPair g v) :=
  ((g.continuous.measurable.comp measurable_snd).mul mv).stronglyMeasurable.integral_prod_right'

theorem testPairDensity (g : C_c(ℝ, ℝ)) {v : Ω → ℝ → ℝ}
    (mv : Measurable fun p : Ω × ℝ => v p.1 p.2) (nn : ∀ w x, 0 ≤ v w x) (w : Ω) :
    (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (v w x))) = testPair g v w := by
  have me : Measurable (fun x => v w x) := mv.comp (measurable_const.prodMk measurable_id)
  rw [integral_withDensity_eq_integral_toReal_smul me.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (nn w x),smul_eq_mul,mul_comm])

variable [IsProbabilityMeasure P]

theorem sectionMean (step : ∀ n x,
    P[fun w => f (n+1) w x | G n] =ᵐ[P] fun w => f n w x) (n : ℕ) (x : ℝ) :
    (∫ w, f n w x ∂P) = ∫ w, f 0 w x ∂P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← integral_condExp (G.le n),integral_congr_ae (step n x)]
    exact ih

theorem spatialBounds (g : C_c(ℝ, ℝ)) {v : Ω → ℝ → ℝ}
    (mv : Measurable fun p : Ω × ℝ => v p.1 p.2) (nn : ∀ w x, 0 ≤ v w x)
    (i : ∀ x, Integrable (fun w => v w x) P)
    {C : ℝ} (bound : ∀ x, g x ≠ 0 → (∫ w, v w x ∂P) ≤ C) :
    Integrable (fun p : Ω × ℝ => g p.2 * v p.1 p.2) (P.prod volume) ∧
      (∫ w, ‖testPair g v w‖ ∂P) ≤ ∫ x, ‖g x‖ * C := by
  have me : Measurable fun p : Ω × ℝ => g p.2 * v p.1 p.2 :=
    (g.continuous.measurable.comp measurable_snd).mul mv
  have h (x) : (∫ w, ‖g x * v w x‖ ∂P) ≤ ‖g x‖ * C := by
    simp_rw [norm_mul,Real.norm_of_nonneg (nn _ _),integral_const_mul]
    by_cases hx : g x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (bound x hx) (norm_nonneg _)
  have j : Integrable (fun p : Ω × ℝ => g p.2 * v p.1 p.2) (P.prod volume) := by
    refine (integrable_prod_iff' me.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun x => (i x).const_mul (g x)), ?_⟩
    refine (g.integrable.norm.mul_const C).mono'
      me.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact h x
  refine ⟨j, (integral_mono j.integral_prod_left.norm j.integral_norm_prod_left
    (fun _ => norm_integral_le_integral_norm _)).trans ?_⟩
  rw [integral_integral_swap (f := fun w x => ‖g x * v w x‖) j.norm]
  exact integral_mono j.norm.integral_prod_right (g.integrable.norm.mul_const _) h

theorem martingaleTest (g : C_c(ℝ, ℝ))
    (ad : ∀ n, Measurable[(G n).prod (inferInstance : MeasurableSpace ℝ)] fun p : Ω × ℝ => f n p.1 p.2)
    (i : ∀ n x, Integrable (fun w => f n w x) P)
    (j : ∀ n, Integrable (fun p : Ω × ℝ => g p.2 * f n p.1 p.2) (P.prod volume))
    (step : ∀ n x, P[fun w => f (n+1) w x | G n] =ᵐ[P] fun w => f n w x) :
    Martingale (fun n => testPair g (f n)) G P := by
  have a (n) : StronglyMeasurable[G n] (testPair g (f n)) := @testPairMeas Ω (G n) g _ (ad n)
  refine martingale_nat a (fun n => (j n).integral_prod_left) (fun n => ?_)
  refine ae_eq_condExp_of_forall_setIntegral_eq (G.le n) (j (n+1)).integral_prod_left
    (fun _ _ _ => (j n).integral_prod_left.integrableOn) ?_ (a n).aestronglyMeasurable
  intro S hs _
  have swap (k) : (∫ w in S, testPair g (f k) w ∂P) = ∫ x, g x * ∫ w in S, f k w x ∂P := by
    unfold testPair
    rw [integral_integral_swap (f := fun w x => g x * f k w x)
      ((j k).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
    simp_rw [integral_const_mul]
  change (∫ w in S, testPair g (f n) w ∂P) = ∫ w in S, testPair g (f (n+1)) w ∂P
  rw [swap,swap]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← setIntegral_condExp (G.le n) (i (n+1) x) hs,integral_congr_ae
    (ae_restrict_of_ae (step n x))]


theorem testConvergence (g : C_c(ℝ, ℝ))
    (ad : ∀ n, Measurable[(G n).prod (inferInstance : MeasurableSpace ℝ)]
      fun p : Ω × ℝ => f n p.1 p.2)
    (nn : ∀ n w x, 0 ≤ f n w x) (i : ∀ n x, Integrable (fun w => f n w x) P)
    (start : ∀ a b : ℝ, ∃ C, ∀ x ∈ Icc a b, (∫ w, f 0 w x ∂P) ≤ C)
    (step : ∀ n x, P[fun w => f (n+1) w x | G n] =ᵐ[P] fun w => f n w x) :
    ∀ᵐ w ∂P, ∃ a, Tendsto (fun n => testPair g (f n) w) atTop (𝓝 a) := by
  obtain ⟨k,hg⟩ := compactBox g
  obtain ⟨C,hC⟩ := start (-k) k
  have bound (n x) (ne : g x ≠ 0) : (∫ w, f n w x ∂P) ≤ C := by
    rw [sectionMean step n x]
    exact hC x (by_contra fun hx => ne (hg x hx))
  have j (n) := spatialBounds g ((ad n).mono (MeasurableSpace.prod_mono (G.le n) le_rfl) le_rfl)
    (nn n) (i n) (bound n)
  have ma := martingaleTest g ad i (fun n => (j n).1) step
  refine ma.submartingale.exists_ae_tendsto_of_bdd
    (lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := ∫ x, ‖g x‖ * C)))
  rw [eLpNorm_one_eq_lintegral_eNorm (ma.integrable n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (ma.integrable n)]
  exact ENNReal.ofReal_le_ofReal (j n).2

noncomputable def fieldMeasure (f : ℕ → Ω → ℝ → ℝ) (n : ℕ) (w : Ω) :=
  volume.withDensity (fun x => ENNReal.ofReal (f n w x))

theorem martingaleMeasure (ad : ∀ n, Measurable[(G n).prod (inferInstance : MeasurableSpace ℝ)]
      fun p : Ω × ℝ => f n p.1 p.2)
    (nn : ∀ n w x, 0 ≤ f n w x) (i : ∀ n x, Integrable (fun w => f n w x) P)
    (start : ∀ a b : ℝ, ∃ C, ∀ x ∈ Icc a b, (∫ w, f 0 w x ∂P) ≤ C)
    (step : ∀ n x, P[fun w => f (n+1) w x | G n] =ᵐ[P] fun w => f n w x)
    (fin : ∀ w n, IsLocallyFiniteMeasure (fieldMeasure f n w)) :
    ∃ B : Ω → Measure ℝ, Measurable[⨆ n, G n] B ∧ (∀ w, IsLocallyFiniteMeasure (B w)) ∧
      ∀ᵐ w ∂P, realVague (fun n => fieldMeasure f n w) (B w) ∧
        vagueOn (fun n => fieldMeasure f n w) (B w) := by
  have eq (g : C_c(ℝ, ℝ)) (n w) :
      (∫ x, g x ∂fieldMeasure f n w) = testPair g (f n) w :=
    testPairDensity g ((ad n).mono (MeasurableSpace.prod_mono (G.le n) le_rfl) le_rfl) (nn n) w
  refine randomRiesz _ fin ?_ ?_
  · intro g n
    simp_rw [eq]
    exact (@testPairMeas Ω (G n) g _ (ad n)).measurable.mono
      (le_iSup (fun n => G n) n) le_rfl
  · intro g
    unfold testConverges
    simp_rw [eq]
    exact testConvergence g ad nn i start step

end CriticalGeometry
