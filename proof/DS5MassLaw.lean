import DS5WhiteBounds

/-! Realize both scalar reads as masses on the original rectangle of
    measurable random measures with the specified atom or density. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Unified Unified.Stable SheTheorem
open DS5.Box DS5.Gauss DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Mass
set_option maxHeartbeats 2300000

def B := timeBox ×ˢ spaceBox
theorem B_meas : MeasurableSet B :=
  (show MeasurableSet timeBox from measurable_coe_nnreal_real measurableSet_Icc).prod
    (show MeasurableSet spaceBox from measurableSet_Icc)
theorem inside : ∀ᵐ p ∂area, p ∈ B :=
  area_mem.mono fun _ h => ⟨h.1,abs_le.mp h.2⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {ε ξ γ q d H c C : ℝ} {u : Paths.Field Ω}

def marked (D : MarkedPRM a P F) (ε ξ γ : ℝ) (u : Paths.Field Ω) (ω : Ω) : Measure XY :=
  ENNReal.ofReal (actualMass D ε ξ γ u ω) •
    Measure.dirac (First.τ D (markBox a ε) ω,First.loc D (markBox a ε) ω)

theorem marked_meas [F.IsComplete P] (D : MarkedPRM a P F) (ε ξ γ : ℝ)
    (hu : Paths.PredictableField F.predictable u) :
    Measurable (marked D ε ξ γ u) := by
  let A := markBox a ε
  have ms := First.site_meas D A
  have h : Measurable (actualMass D ε ξ γ u) :=
    ((pred_val a ε ξ γ hu).measurable.comp (measurable_id.prodMk ms)).indicator
      (First.present_meas D A)
  have mxy : Measurable (fun ω => (First.τ D A ω,First.loc D A ω)) :=
    ms.fst.prodMk ms.snd.fst
  apply Measure.measurable_of_measurable_coe
  intro E he
  simp only [marked,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ he]
  exact h.ennreal_ofReal.mul ((measurable_const.indicator he).comp mxy)

theorem marked_finite (D : MarkedPRM a P F) (ε ξ γ : ℝ) (u : Paths.Field Ω) (ω : Ω) :
    IsFiniteMeasure (marked D ε ξ γ u ω) := by
  constructor
  simp [marked,Measure.smul_apply,ENNReal.ofReal_lt_top]

theorem marked_mass (D : MarkedPRM a P F) (u : Paths.Field Ω)
    (he : 0 < ε) (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    (fun ω => (marked D ε ξ γ u ω).real B) =ᵐ[P] actualMass D ε ξ γ u := by
  let A := markBox a ε
  filter_upwards [First.first_at D A] with ω h
  by_cases k : ω ∈ First.present D A
  · have hp := (h k).1.1.1
    have hx : (First.τ D A ω,First.loc D A ω) ∈ B := ⟨hp.1,hp.2.1⟩
    have hn : 0 ≤ actualMass D ε ξ γ u ω := by
      rw [actualMass,First.read,indicator_of_mem k]
      exact (point_upper he hξ hg hg' zero_lt_one u (ω,First.site D A ω) hp).1
    rw [marked,measureReal_def,Measure.smul_apply,Measure.dirac_apply' _ B_meas,
      indicator_of_mem hx,Pi.one_apply,smul_eq_mul,mul_one,ENNReal.toReal_ofReal hn]
  · change ω ∉ First.present D (markBox a ε) at k
    simp [marked,actualMass,First.read,k,measureReal_def]

def density (ξ γ : ℝ) (u : Paths.Field Ω) (x : Ω × XY) :=
  (sqrt 2 / sqrt (area.real univ)) * b ξ γ u x
def white (ξ γ : ℝ) (u : Paths.Field Ω) (ω : Ω) :=
  area.withDensity (fun p => ENNReal.ofReal (density ξ γ u (ω,p)))

theorem observable_amp_general (ξ γ : ℝ) (hm : Measurable (fld u)) :
    Measurable (b ξ γ u) := by
  unfold b amp
  fun_prop

theorem white_meas (ξ γ : ℝ) (hm : Measurable (fld u)) : Measurable (white ξ γ u) := by
  have h : Measurable (density ξ γ u) := measurable_const.mul (observable_amp_general ξ γ hm)
  apply Measure.measurable_of_measurable_coe
  intro E he
  simp only [white,withDensity_apply _ he]
  exact h.ennreal_ofReal.lintegral_prod_right'

theorem white_mass (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hm : Measurable (fld u)) :
    (fun ω => (white ξ γ u ω).real B) = total ξ γ u := by
  have h : Measurable (density ξ γ u) := measurable_const.mul (observable_amp_general ξ γ hm)
  funext ω
  have hd : Measurable (fun p => density ξ γ u (ω,p)) :=
    h.comp (measurable_const.prodMk measurable_id)
  have hn : ∀ᵐ p ∂area, 0 ≤ density ξ γ u (ω,p) := ae_of_all _ fun p =>
    mul_nonneg (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (amp_bounds hξ hg hg' (u p.1 ω p.2).coe_nonneg).1
  change (white ξ γ u ω).real B = ∫ p, density ξ γ u (ω,p) ∂area
  rw [white,measureReal_def,withDensity_apply _ B_meas,
    Measure.restrict_eq_self_of_ae_mem inside,
    integral_eq_lintegral_of_nonneg_ae hn hd.aestronglyMeasurable]

theorem finite_white (ξ γ : ℝ) (ω : Ω)
    (h : Integrable (fun p => b ξ γ u (ω,p)) area) :
    IsFiniteMeasure (white ξ γ u ω) := by
  have hd : Integrable (fun p => density ξ γ u (ω,p)) area := h.const_mul _
  constructor
  rw [white,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_norm _).mp hd.2)
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (le_abs_self _)

def Bounds (P : Measure Ω) (F : Filtration ℝ≥0 m) (q c C : ℝ) (S : Ω → ℝ) : Prop :=
  Integrable S P ∧ Integrable (fun ω => (S ω)^q) P ∧
    ∀ᵐ ω ∂P, c ≤ P[S | F 0] ω ∧ P[(fun x => (S x)^q) | F 0] ω ≤ C

theorem bounds_congr {S T : Ω → ℝ} (h : S =ᵐ[P] T) (ht : Bounds P F q c C T) :
    Bounds P F q c C S := by
  have hq : (fun x => S x^q) =ᵐ[P] (fun x => T x^q) :=
    h.mono fun _ a => congrArg (fun x : ℝ => x^q) a
  refine ⟨ht.1.congr h.symm,ht.2.1.congr hq.symm,?_⟩
  filter_upwards [ht.2.2,condExp_congr_ae (m:=F 0) h,condExp_congr_ae (m:=F 0) hq]
    with ω a b d
  rwa [b,d]

#print axioms marked_mass
#print axioms white_mass
#print axioms finite_white
#print axioms bounds_congr
end DS5.Mass
