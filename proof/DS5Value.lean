import DS5Box
import DS5Source

/-! Exact source amplitude for the lower-half mark map. It is zero if the
    band is empty or the first mark is at or above the midpoint. -/
noncomputable section
open MeasureTheory Set Filter Real Unified Unified.Stable DS5.Marks DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Box
set_option maxHeartbeats 1600000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {ε ξ γ q d R : ℝ}
  {u : Paths.Field Ω}

def valAt (a : Index) (ε ξ γ : ℝ) (u : Paths.Field Ω) (x : Ω × Point) :=
  if cdf a ε x.2.2.2 < 1/2 then
    amp ξ γ (lifted (fld u) x) * (raiseMark a ε x.2.2.2 - x.2.2.2) else 0

def actualMass (D : MarkedPRM a P F) (ε ξ γ : ℝ) (u : Paths.Field Ω) :=
  First.read D (markBox a ε) (valAt a ε ξ γ u)

def branch (D : MarkedPRM a P F) (ε : ℝ) :=
  First.present D (markBox a ε) ∩ {ω | cdf a ε (First.old D (markBox a ε) ω) < 1/2}

def output (D : MarkedPRM a P F) (ε : ℝ) (ω : Ω) :=
  raiseMark a ε (First.old D (markBox a ε) ω)

theorem mass_formula (D : MarkedPRM a P F) (ε ξ γ : ℝ) (u : Paths.Field Ω) (ω : Ω) :
    let p := First.site D (markBox a ε) ω
    actualMass D ε ξ γ u ω = firstSource a ε (ω ∈ First.present D (markBox a ε))
      p.2.2 (amp ξ γ (u p.1 ω p.2.1)) := by
  classical
  by_cases h : ω ∈ First.present D (markBox a ε) <;>
    simp [actualMass,First.read,firstSource,h,valAt,lifted,fld]

theorem pred_val (a : Index) (ε ξ γ : ℝ) (hu : Paths.PredictableField F.predictable u) :
    MarkedPredictable F (valAt a ε ξ γ u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let H := fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (u p.1.1 p.1.2 p.2.1 : ℝ)
  let z := fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.2
  have mh : Measurable H := measurable_coe_nnreal_real.comp
    (Measurable.comp hu (measurable_fst.prodMk measurable_snd.fst))
  have mz : Measurable z := measurable_snd.snd
  have mc := (cdf_meas a ε).comp mz
  have ma : Measurable (fun p => amp ξ γ (H p)) := by
    unfold amp
    fun_prop
  have mr : Measurable (fun p => raiseMark a ε (z p)) :=
    (quantile_meas a ε).comp (mc.add measurable_const)
  exact Measurable.ite (measurableSet_lt mc measurable_const)
    (ma.mul (mr.sub mz)) measurable_const

theorem amp_power {x : ℝ} (hx : 0 ≤ x) (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hq : 0 < q) : (amp ξ γ x)^q ≤ 1 + x^q := by
  obtain ⟨hn,hb⟩ := amp_bounds hξ hg hg' hx
  refine (rpow_le_rpow hn hb hq.le).trans ?_
  rcases le_total x 1 with h|h
  · exact (rpow_le_one (rpow_nonneg hx _) (rpow_le_one hx h hg) hq.le).trans
      (le_add_of_nonneg_right (rpow_nonneg hx q))
  · exact (rpow_le_rpow (rpow_nonneg hx _) (rpow_le_self_of_one_le h hg') hq.le).trans
      (le_add_of_nonneg_left zero_le_one)

theorem point_upper (he : 0 < ε) (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hq : 0 < q) (u : Paths.Field Ω) (x : Ω × Point)
    (hx : x.2 ∈ (markBox a ε).carrier) :
    0 ≤ valAt a ε ξ γ u x ∧
    (valAt a ε ξ γ u x)^q ≤ ε^q * (1 + (lifted (fld u) x)^q) := by
  have hu : 0 ≤ lifted (fld u) x := (u x.2.1 x.1 x.2.2.1).coe_nonneg
  have hb := (amp_bounds hξ hg hg' hu).1
  have hp := amp_power hu hξ hg hg' hq
  unfold valAt
  split
  · rename_i h
    obtain ⟨_,_,hl,hh⟩ := raised_bounds a he hx.2.2 h
    have hd := (gap_pos a he).le.trans hl
    refine ⟨mul_nonneg hb hd,?_⟩
    rw [mul_rpow hb hd,mul_comm (ε^q)]
    exact mul_le_mul hp (rpow_le_rpow hd hh hq.le) (rpow_nonneg hd _)
      (add_nonneg zero_le_one (rpow_nonneg hu _))
  · rw [zero_rpow hq.ne']
    exact ⟨le_rfl,mul_nonneg (rpow_nonneg he.le _) (add_nonneg zero_le_one (rpow_nonneg hu _))⟩

theorem val_int (he : 0 < ε) (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hq : 0 < q) (hu : Paths.PredictableField F.predictable u)
    (hi : Integrable (fun x => (fld u x)^q) (P.prod area)) (a : Index) :
    Integrable (fun x => (valAt a ε ξ γ u x)^q) (P.prod (law a ε)) := by
  have hv := pred_val a ε ξ γ hu
  have him : Integrable (fun x => (lifted (fld u) x)^q) (P.prod (law a ε)) :=
    lift_int a ε (g:=fun x => (fld u x)^q) ((predict hu).measurable.pow_const q) hi
  have hm := ((integrable_const (μ:=P.prod (law a ε)) (1:ℝ)).add him).const_mul (ε^q)
  apply hm.mono' (hv.measurable.pow_const q).aestronglyMeasurable
  have hb : ∀ᵐ x ∂P.prod (law a ε), x.2 ∈ (markBox a ε).carrier :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (markBox a ε).measurable)
  filter_upwards [hb] with x hx
  obtain ⟨hn,h⟩ := point_upper he hξ hg hg' hq u x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hn _)]
  exact h

theorem val_int_one (he : 0 < ε) (hξ : 0 ≤ ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hu : Paths.PredictableField F.predictable u) (hi : Integrable (fld u) (P.prod area))
    (a : Index) : Integrable (valAt a ε ξ γ u) (P.prod (law a ε)) := by
  have h := val_int he hξ hg hg' (q:=1) zero_lt_one hu (by simpa using hi) a
  simpa only [Real.rpow_one] using h

/-- For any map implementing the prescribed configuration action, the
    scalar first-point read is the mass of the actual equation's source on B. -/
theorem source_box (D : MarkedPRM a P F) {T : Ω → Ω} (ht : QuasiMeasurePreserving T P P)
    (he : 0 < ε) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {A : Set ℝ} (ha : spaceBox ⊆ A) (u : Paths.Field Ω)
    (hc : First.Replaces D (markBox a ε) T (branch D ε) (output D ε)) :
    (fun ω => (First.source D (markBox a ε) T A ξ γ u ω).real (timeBox ×ˢ spaceBox)) =ᵐ[P]
      actualMass D ε ξ γ u := by
  classical
  let W := markBox a ε
  filter_upwards [First.source_law ht hc A ξ γ u,First.first_at D W] with ω hw hf
  rw [mass_formula]
  by_cases h : ω ∈ branch D ε
  · have hp := (hf h.1).1.1.1
    have hz : First.old D W ω ∈ DS5.Marks.band ε := hp.2.2
    have hy : First.loc D W ω ∈ A := ha hp.2.1
    have hx : (First.τ D W ω,First.loc D W ω) ∈ timeBox ×ˢ spaceBox := ⟨hp.1,hp.2.1⟩
    have hm : 0 ≤ output D ε ω - First.old D W ω :=
      (gap_pos a he).le.trans (raised_bounds a he hz h.2).2.2.1
    have hn := (amp_bounds hξ.le hg hg'
      (u (First.τ D W ω) ω (First.loc D W ω)).coe_nonneg).1
    rw [hw.2 h,measureReal_def,Measure.smul_apply,
      Measure.dirac_apply' _ ((show MeasurableSet timeBox from
        measurable_coe_nnreal_real measurableSet_Icc).prod
          (show MeasurableSet spaceBox from measurableSet_Icc)),
      indicator_of_mem hx,smul_eq_mul,Pi.one_apply,mul_one,amp_eq hy,ENNReal.toReal_ofReal (mul_nonneg hm hn)]
    change _ = firstSource a ε (ω ∈ First.present D W) (First.old D W ω)
      (amp ξ γ (u (First.τ D W ω) ω (First.loc D W ω)))
    rw [firstSource,if_pos (show ω ∈ First.present D W ∧ cdf a ε (First.old D W ω) < 1/2 from h)]
    exact mul_comm _ _
  · rw [hw.1 h]
    have nh : ¬(ω ∈ First.present D W ∧ cdf a ε (First.site D W ω).2.2 < 1/2) := h
    rw [firstSource,if_neg nh]
    simp [measureReal_def]

#print axioms mass_formula
#print axioms pred_val
#print axioms val_int
#print axioms val_int_one
#print axioms source_box
end DS5.Box
