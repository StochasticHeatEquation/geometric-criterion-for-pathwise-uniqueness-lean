import Unified.DotTakeover.GroupBoxLocal

/- A finite, measurable selection of centers for each compact window.
   Approximation uses actual point values of the chosen density version. -/
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxTight

theorem mesh (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ S : Set ℝ, S.Finite ∧ S ⊆ interval n ∧ ∃ q : ℝ → S,
      Measurable q ∧ ∀ x ∈ interval n, |x - (q x).val| < d := by
  classical
  obtain ⟨S,hS,hf,hs⟩ := (interval_compact n).finite_cover_balls hd
  obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hs (show (0:ℝ) ∈ interval n by
    rw [mem_interval,abs_zero]; positivity))
  let := hf.fintype
  let : Nonempty S := ⟨⟨z,hz⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat S
  have hx (x : ℝ) : ∃ k, x ∉ interval n ∨ |x - (e k).val| < d := by
    by_cases hi : x ∈ interval n
    · obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs hi)
      obtain ⟨k,hk⟩ := he ⟨y,hy⟩
      refine ⟨k,.inr ?_⟩
      rw [hk]
      simpa only [Real.dist_eq] using (Metric.mem_ball.mp hy')
    exact ⟨0,.inl hi⟩
  refine ⟨S,hf,hS,fun x => e (Nat.find (hx x)),(measurable_of_countable e).comp
    (measurable_find hx ?_),fun x h => (Nat.find_spec (hx x)).resolve_left (not_not.mpr h)⟩
  intro k
  exact (show MeasurableSet (interval n) from measurableSet_Icc).compl.union
    (measurableSet_lt (show Measurable (fun x : ℝ => |x - (e k).val|) by fun_prop) measurable_const)

section
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {q : ℝ → I}

theorem step_mem (n : ℕ) (hq : Measurable q) (p : I → ℝ) :
    MemLp (fun x => p (q x)) 1 (measure n) :=
  MemLp.of_bound ((measurable_of_finite p).comp hq).aestronglyMeasurable ‖p‖
    (ae_of_all _ fun x => norm_le_pi_norm p (q x))

def step (n : ℕ) (hq : Measurable q) : (I → ℝ) →ₗ[ℝ] Block n where
  toFun p := (step_mem n hq p).toLp _
  map_add' p p' := by
    apply Lp.ext
    exact (step_mem n hq (p+p')).coeFn_toLp.trans
      (((step_mem n hq p).coeFn_toLp.add (step_mem n hq p').coeFn_toLp).symm.trans
        (Lp.coeFn_add _ _).symm)
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [(step_mem n hq (c • p)).coeFn_toLp,(step_mem n hq p).coeFn_toLp,
      Lp.coeFn_smul c ((step_mem n hq p).toLp _)] with x ha hb hc
    change _ = (c • (step_mem n hq p).toLp _ : Block n) x
    rw [ha,hc]
    exact congrArg (c • ·) hb.symm

theorem step_ae (n : ℕ) (hq : Measurable q) (p : I → ℝ) :
    (step n hq p : ℝ → ℝ) =ᵐ[measure n] fun x => p (q x) :=
  (step_mem n hq p).coeFn_toLp
end

theorem small_mesh (n : ℕ) {H : ℝ} (hH : 0 < H) (C : ℝ)
    {z : ℝ≥0∞} (hz : 0 < z) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ENNReal.ofReal (C * d^H) * measure n univ ≤ z := by
  have ht : Tendsto (fun d : ℝ => ENNReal.ofReal (C*d^H)) (𝓝[>] 0) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 H (Or.inr hH.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa only [Real.zero_rpow hH.ne',mul_zero,ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal (hp.const_mul C))
  have h := ENNReal.Tendsto.mul_const ht (Or.inr (measure_ne_top (measure n) univ))
  rw [zero_mul] at h
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have hu : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨d,hd,h1,h2⟩ := (hp.and (hu.and (h.eventually (gt_mem_nhds hz)))).exists
  exact ⟨d,hd,h1.le,h2.le⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {C H : ℝ}

theorem error_probability {S : Set ℝ} [Fintype S] (hs : S ⊆ interval n)
    {q : ℝ → S} (hq : Measurable q) {d : ℝ}
    (hq' : ∀ x ∈ interval n, |x - (q x).val| < d) (hd : d ≤ 1)
    (hC : 0 ≤ C) (hH : 0 < H)
    (f : Ω → ℝ → ℝ) (hm : Measurable (Function.uncurry f))
    (hi : ∀ᵐ w ∂P, Integrable (f w))
    (diff : ∀ x ∈ interval n, ∀ y ∈ interval n, |x-y| ≤ 1 →
      (∫⁻ w, ‖f w x - f w y‖ₑ ∂P) ≤ ENNReal.ofReal (C*|x-y|^H))
    [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞}
    (he : ENNReal.ofReal (C*d^H) * measure n univ ≤ ε * ENNReal.ofReal r) :
    P {w | r < dist ((pack (f w)).val n) (step n hq (fun y => f w y.val))} ≤ ε := by
  let D := fun w => ∫⁻ x, ‖f w x - f w (q x).val‖ₑ ∂measure n
  have hg : Measurable (fun p : Ω × ℝ => ‖f p.1 p.2 - f p.1 (q p.2).val‖ₑ) :=
    (hm.sub (hm.comp (measurable_fst.prodMk
      (measurable_subtypeVal.comp (hq.comp measurable_snd))))).eNorm
  have hmD : Measurable D := hg.lintegral_prod_right'
  have hr' := (ENNReal.ofReal_pos.mpr hr).ne'
  refine le_trans (measure_mono_ae ?_) ((meas_ge_le_lintegral_div hmD.aemeasurable hr'
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_iff hr' ENNReal.ofReal_ne_top).mpr ?_))
  · filter_upwards [hi] with w hw hd'
    have heq : ‖(pack (f w)).val n - step n hq (fun y => f w y.val)‖ₑ = D w := by
      rw [Lp.eNorm_def,eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
        ((pack_ae hw n).sub (step_ae n hq (fun y => f w y.val))))]
      exact eLpNorm_one_eq_lintegral_eNorm
        (((Lp.memLp ((pack (f w)).val n)).aestronglyMeasurable.sub
          (Lp.memLp (step n hq (fun y => f w y.val))).aestronglyMeasurable).congr
          ((pack_ae hw n).sub (step_ae n hq (fun y => f w y.val))))
    change ENNReal.ofReal r ≤ D w
    rw [← heq,← ofReal_norm,← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hd')
  unfold D
  rw [lintegral_lintegral_swap (f := fun w x => ‖f w x - f w (q x).val‖ₑ) hg.aemeasurable]
  refine le_trans ?_ he
  rw [← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (interval n) from measurableSet_Icc)]
    with x hx
  have hy := (hq' x hx).le
  exact (diff x hx _ (hs (q x).property) (hy.trans hd)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hy hH.le) hC))

end SHEClosed.Actual.BoxTight
#print axioms SHEClosed.Actual.BoxTight.mesh
#print axioms SHEClosed.Actual.BoxTight.error_probability
