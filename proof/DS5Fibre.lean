import DS5Freeze

/-! Conditional field averages at random initial measures from deterministic
    ordinary paths. All integrability assertions are proved under the same
    joint law, including for arbitrary initial events. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Unified DS5.Box DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Freeze
set_option maxHeartbeats 380000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Ξ : Type*} [MeasurableSpace Ξ] {Z : Ω → Ξ}
  {g : Ω → FiniteMeasure ℝ} {A : Set Ω}
  {f : (FiniteMeasure ℝ × Ξ) × XY → ℝ} {c C q d H : ℝ}

theorem diagonal_cond (mg : Measurable[F 0] g) (mz : Measurable Z)
    (hi : Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    (mf : Measurable f) (hf : ∀ p, 0 ≤ f p)
    (hb : ∀ᵐ ω ∂P, Averaged P (freeze f Z (g ω)) c C) :
    Integrable (diagonal f Z g) (P.prod area) ∧
      ∀ᵐ ω ∂P, c ≤ P[mean (diagonal f Z g) | F 0] ω ∧
        P[mean (diagonal f Z g) | F 0] ω ≤ C := by
  have i := diagonal_int mg mz hi mf hf hb
  have im := mean_int i
  have mm : Measurable (mean f) :=
    measurable_const.mul mf.stronglyMeasurable.integral_prod_right'.measurable
  let k := fun ω => ∫ β, mean f (g ω,Z β) ∂P
  have km : Measurable[F 0] k := by
    have h : Measurable (fun p : FiniteMeasure ℝ × Ω => mean f (p.1,Z p.2)) :=
      mm.comp (measurable_fst.prodMk (mz.comp measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable.comp mg
  have ik : Integrable k P := by
    apply (integrable_const (μ:=P) C).mono'
      (km.mono (F.le 0) le_rfl).aestronglyMeasurable
    filter_upwards [hb] with ω wh
    have hn : 0 ≤ k ω := integral_nonneg fun _ =>
      mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (integral_nonneg fun _ => hf _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact wh.2.2
  have e : k =ᵐ[P] P[mean (diagonal f Z g) | F 0] :=
    ae_eq_condExp_of_forall_setIntegral_eq (F.le 0) im
      (fun _ _ _ => ik.integrableOn)
      (fun _ ha _ => (fresh_section mg mz hi ha mm im).symm) km.aestronglyMeasurable
  refine ⟨i,?_⟩
  filter_upwards [hb,e] with ω wh hw
  rw [← hw]
  exact wh.2

theorem average_eq {v : Ω × XY → ℝ} (i : Integrable v (P.prod area)) :
    (∫ ω, mean v ω ∂P) = 8 * ∫ p, v p ∂P.prod area := by
  simp only [mean,integral_const_mul,integral_prod _ i]

theorem averages {u : Paths.Field Ω} (h : FieldBounds P F u q d H) (hq : 1 < q) :
    Averaged P (fld u) (8*d) (1+H) ∧ Averaged P (fun p => (fld u p)^q) 0 H := by
  let v := fun p => (fld u p)^q
  have h0 (p : Ω × XY) : 0 ≤ fld u p := (u p.2.1 p.1 p.2.2).coe_nonneg
  have h1 : 8*d ≤ ∫ ω, mean (fld u) ω ∂P := by
    have z := integral_mono_ae (μ:=P) (integrable_const (8*d)) integrable_condExp h.first
    simpa only [integral_const,probReal_univ,one_smul,integral_condExp (F.le 0)] using z
  have h2 : (∫ ω, mean v ω ∂P) ≤ H := by
    have z := integral_mono_ae (μ:=P) integrable_condExp (integrable_const H) h.power
    simpa only [v,integral_const,probReal_univ,one_smul,integral_condExp (F.le 0)] using z
  have hv : Integrable v (P.prod area) := h.power_int
  refine ⟨⟨h.first_int,h1,?_⟩,hv,?_,h2⟩
  · have p : fld u ≤ (fun _ => (1:ℝ)) + v := by
      intro x
      change fld u x ≤ 1 + (fld u x)^q
      rcases le_total (fld u x) 1 with hx|hx
      · exact hx.trans (le_add_of_nonneg_right (rpow_nonneg (h0 x) _))
      · exact (Real.self_le_rpow_of_one_le hx hq.le).trans (le_add_of_nonneg_left zero_le_one)
    have a := integral_mono h.first_int ((integrable_const _).add hv) p
    have e : (P.prod area).real univ = 1/8 := by
      rw [← area_mass,measureReal_def,measureReal_def]
      have eu : (univ : Set (Ω × XY)) = (univ : Set Ω) ×ˢ (univ : Set XY) := by ext; simp
      rw [eu,Measure.prod_prod,measure_univ,one_mul]
    simp only [Pi.add_apply] at a
    rw [integral_add (integrable_const (1:ℝ)) hv,integral_const,smul_eq_mul,e] at a
    rw [average_eq h.first_int]
    rw [average_eq hv] at h2
    linarith only [a,h2]
  · rw [average_eq hv]
    exact mul_nonneg (by norm_num) (integral_nonneg fun x => rpow_nonneg (h0 x) _)

def rule (V : Paths.Field (FiniteMeasure ℝ × Ξ)) (g : Ω → FiniteMeasure ℝ) (Z : Ω → Ξ) :
    Paths.Field Ω := fun t ω y => V t (g ω,Z ω) y

theorem conditional_field (mg : Measurable[F 0] g) (mz : Measurable Z)
    (hi : Indep (F 0) (MeasurableSpace.comap Z inferInstance) P)
    {V : Paths.Field (FiniteMeasure ℝ × Ξ)} (mv : Measurable (fld V)) (hq : 1 < q)
    (hb : ∀ᵐ ω ∂P, FieldBounds P F (rule V (fun _ => g ω) Z) q d H) :
    FieldBounds P F (rule V g Z) q d H := by
  have nn (p : (FiniteMeasure ℝ × Ξ) × XY) : 0 ≤ fld V p :=
    (V p.2.1 p.1 p.2.2).coe_nonneg
  obtain ⟨i,k⟩ := diagonal_cond mg mz hi mv nn (c:=8*d) (C:=1+H)
    (hb.mono fun _ h => (averages h hq).1)
  obtain ⟨j,v⟩ := diagonal_cond mg mz hi (mv.pow_const q)
    (fun x => rpow_nonneg (nn x) q) (c:=0) (C:=H)
    (hb.mono fun _ h => (averages h hq).2)
  exact ⟨i,j,k.mono (fun _ h => h.1),v.mono (fun _ h => h.2)⟩

#print axioms diagonal_cond
#print axioms averages
#print axioms conditional_field
end DS5.Freeze
