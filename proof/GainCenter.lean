import GainBound

/-! The clipped increments have nonnegative conditional means under Q.
The centered variables have the same uniform second-moment bound and
are orthogonal on disjoint time intervals in reverse mesh order. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory SheTheorem Unified Unified.Couple
open scoped NNReal ENNReal
namespace SHEUnified.DC30
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d : ℝ}
    {s t : ℝ≥0} {K : ℝ}

theorem Likelihood.inc_center_nonneg (h : Likelihood P F X Y d) (hs : s ≤ t) (ht : t ≤ 2)
    (hk : 1 ≤ K) :
    let Q := massLaw P X Y d
    0 ≤ᵐ[Q] Q[inc K X Y d s t | F s] := by
  intro Q
  have : IsProbabilityMeasure Q := h.prob
  have hi := (h.inc_second hs ht hk).1
  have ht' := (h.mart.1 t).measurable.mono (F.le _) le_rfl
  have hm := (h.inc_meas hs K).mono (F.le _) le_rfl
  have hv := ((h.mart.integrable t).const_mul (K^2+1)).add ((h.mart.integrable s).const_mul 4)
  have hz : Integrable (fun ω => ratioTwo X Y d t ω * inc K X Y d s t ω) P := by
    refine hv.mono' (ht'.mul hm).aestronglyMeasurable ?_
    filter_upwards [h.nn] with ω hw
    rw [norm_mul,Real.norm_of_nonneg (hw t),Real.norm_eq_abs]
    have he : |inc K X Y d s t ω| ≤ inc K X Y d s t ω ^ 2 + 1 := by
      nlinarith [sq_nonneg (|inc K X Y d s t ω|-1),sq_abs (inc K X Y d s t ω)]
    have hu : ratioTwo X Y d t ω * inc K X Y d s t ω ^ 2 ≤
        K^2 * ratioTwo X Y d t ω + 4 * ratioTwo X Y d s ω :=
      capped_upper (hw _) (hw _) hk
    refine (mul_le_mul_of_nonneg_left he (hw t)).trans ?_
    simp only [Pi.add_apply]
    linarith
  apply ae_le_of_ae_le_trim (hm := F.le s)
  apply ae_nonneg_of_forall_setIntegral_nonneg
    (integrable_condExp.trim (F.le s) stronglyMeasurable_condExp)
  intro B hb _
  rw [← setIntegral_trim (F.le s) stronglyMeasurable_condExp hb,
    setIntegral_condExp (F.le s) (hi.integrable (by norm_num)) hb]
  rw [law_eq,Local16.real_project h.mart h.nn ht (F.mono hs _ hb) (h.inc_meas hs K)]
  have hl := ((h.mart.integrable t).sub (h.mart.integrable s)).integrableOn (s := B)
  have hB : (∫ ω in B, (ratioTwo X Y d t - ratioTwo X Y d s) ω ∂P) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (h.mart.integrable t).integrableOn (h.mart.integrable s).integrableOn,
      h.mart.setIntegral_eq hs hb,sub_self]
  refine hB.symm.le.trans (integral_mono_ae hl hz.integrableOn ?_)
  filter_upwards [ae_restrict_of_ae h.nn] with ω hw
  exact capped_lower (hw s) (hw t) hk

variable {Q : Measure Ω} [IsProbabilityMeasure Q] {G : MeasurableSpace Ω}
    {f g : Ω → ℝ}

def center (Q : Measure Ω) (G : MeasurableSpace Ω) (f : Ω → ℝ) := f - Q[f | G]

omit [IsProbabilityMeasure Q] in
theorem center_mem (G : MeasurableSpace Ω) (hf : MemLp f 2 Q) :
    MemLp (center Q G f) 2 Q :=
  hf.sub (hf.condExp (by norm_num))

theorem center_orthogonal (hG : G ≤ m) (hf : MemLp f 2 Q) (hg : MemLp g 2 Q)
    (hgm : StronglyMeasurable[G] g) :
    (∫ ω, g ω * center Q G f ω ∂Q) = 0 := by
  have he := condExp_mul_of_stronglyMeasurable_left hgm (hg.integrable_mul hf)
    (hf.integrable (by norm_num))
  have hx := integral_congr_ae he
  rw [integral_condExp hG] at hx
  simp only [center,Pi.sub_apply,mul_sub]
  have hy : Integrable (fun ω => g ω * f ω) Q := hg.integrable_mul hf
  have hz : Integrable (fun ω => g ω * Q[f | G] ω) Q :=
    hg.integrable_mul (hf.condExp (by norm_num))
  rw [integral_sub hy hz]
  exact sub_eq_zero.mpr hx

theorem center_le (hG : G ≤ m) (hf : MemLp f 2 Q) :
    (∫ ω, center Q G f ω ^ 2 ∂Q) ≤ ∫ ω, f ω ^ 2 ∂Q := by
  let : MeasurableSpace Ω := m
  have hc : MemLp Q[f | G] 2 Q := hf.condExp (by norm_num)
  have he := center_orthogonal hG hf hc stronglyMeasurable_condExp
  have hz := center_mem G hf
  have hu : Integrable (fun ω => 2 * (Q[f | G] ω * center Q G f ω)) Q :=
    (hc.integrable_mul hz).const_mul (2:ℝ)
  have hv := integral_add hz.integrable_sq hu
  simp only [integral_const_mul,he,mul_zero,add_zero] at hv
  rw [← hv]
  apply integral_mono (hz.integrable_sq.add hu) hf.integrable_sq
  intro ω
  simp only [Pi.add_apply,Pi.mul_apply,center,Pi.sub_apply]
  nlinarith [sq_nonneg (Q[f | G] ω)]

end SHEUnified.DC30
end
#check SHEUnified.DC30.Likelihood.inc_center_nonneg
#print axioms SHEUnified.DC30.Likelihood.inc_center_nonneg
#check SHEUnified.DC30.center_orthogonal
#print axioms SHEUnified.DC30.center_orthogonal
#check SHEUnified.DC30.center_le
#print axioms SHEUnified.DC30.center_le
