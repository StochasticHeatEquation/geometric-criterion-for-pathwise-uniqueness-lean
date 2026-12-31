import Unified.DotTakeover.L40.Defect
import DF5R7Section

/-!
The integrated positive error on the manuscript's entire admissible tail.
The window [a/400,b] covers every s-399h when s ∈ [a,b] and 400h < a.
This avoids a second, more restrictive cutoff for any integrability claim.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem CriticalGeometry
open scoped Topology NNReal ENNReal
namespace Unified.Theory08

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

universe w z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {E : ℕ → ℝ → ℝ → Ω → ℝ}
    {α γ k ρ a b C ε K : ℝ} {n : ℕ}

open CriticalGeometry.L40

def weightedStepLoss (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Φ : FiniteMeasure ℝ → ℝ) (X Y : Paths.Process Ω) (k ρ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ x, weight x * stepLoss P F Φ X Y k ρ n s x

/-- Integrability at every legal index. Translate both endpoints before
applying the two fixed-scale area bounds. -/
theorem admissible_defect_integrable
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (sg : NonnegativeDefect P F Φ X Y k ρ) (ab : a < b) (cut : 400*scale n < a) :
    IntegrableOn (weightedStepLoss P F Φ X Y k ρ n) (Icc a b) := by
  let h := scale n
  let B := area P Φ X Y k ρ
  have hp : 0 < h := scalePos n
  have hu : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change 400*h < a at cut
  have i := areaBand px py mx my mf dom (by positivity : 0 < 402*h)
    (by linarith : 402*h < a+2*h) (b+2*h) k ρ
  have j := areaBand px py mx my mf dom hp (by linarith : h < a+2*h) (b+2*h) k ρ
  have sh : IntegrableOn (fun t => B (402*h) (t+2*h) - B h (t+2*h)) (Icc a b) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ab.le).mp
    apply (IntervalIntegrable.comp_add_right_iff
      (f := fun l => B (402*h) l - B h l) (c := 2*h)).mpr
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by linarith : a+2*h ≤ b+2*h)).mpr (i.sub j)
  have sh' : Integrable (fun t => B (402*h) (t+2*h) - B h (t+2*h))
      (volume.restrict (Icc a b)) := sh
  refine ((sh'.const_mul ((402:ℝ)^ρ)).mul_const (h^ρ)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have e := (localDrop px py mx my mf dom sg hp hu
    (by linarith [hs.1] : 402*h < s+2*h)).2.2.2
  exact ((div_eq_iff (Real.rpow_pos_of_pos hp ρ).ne').mp e).symm

/-- A fixed-index estimate. The positive part is taken in the sample
variable, before any of the three integrations. -/
theorem admissible_error_estimate
    (px : Paths.PathData P F α μ X u) (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (sg : NonnegativeDefect P F Φ X Y k ρ)
    (wx : weightInput P X k ρ (256*402) (a/400) b C)
    (wy : weightInput P Y k ρ (256*402) (a/400) b C)
    (ei : errorInput P F X Y u v k E)
    (ab : a < b) (cut : 400*scale n < a) (he : 0 < ε)
    (bound : ∀ᵐ s ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x, ∀ᵐ ω ∂P,
      max (E n s x ω) 0 ≤ ε * (startWeight X k (scale n) s x ω +
        startWeight Y k (scale n) s x ω) +
        K * zoomLoss P F Φ X Y k ρ (scale n) (s+2*scale n) x ω) :
    let L := weightedStepLoss P F Φ X Y k ρ n
    IntegrableOn L (Icc a b) ∧
    (∀ᵐ s ∂volume.restrict (Icc a b),
      Integrable (fun x => weight x * ∫ ω, max (E n s x ω) 0 ∂P) ∧
      ∀ᵐ x, Integrable (fun ω => max (E n s x ω) 0) P) ∧
    IntegrableOn (spatialError P E n) (Icc a b) ∧
    0 ≤ (∫ s in Icc a b, spatialError P E n s) ∧
    (∫ s in Icc a b, spatialError P E n s) ≤
      2*ε*C*(b-a)*(∫ x, weight x)*scale n^ρ + K * ∫ s in Icc a b, L s := by
  intro L
  let h := scale n
  let R := 2*ε*C*h^ρ
  have hp : 0 < h := scalePos n
  have hu : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  change 400*h < a at cut
  have sub : Icc a b ⊆ Ioi (400*h) := fun _ hs => cut.trans_le hs.1
  have iw (x) : 0 ≤ weight x := (Real.exp_pos _).le
  have pos (s) : 0 ≤ spatialError P E n s :=
    integral_nonneg fun x => mul_nonneg (iw x) (integral_nonneg fun _ => le_max_right _ _)
  obtain ⟨me,ms⟩ := positiveMeasurable ei n
  have jl : Integrable L (volume.restrict (Icc a b)) :=
    admissible_defect_integrable px py mx my mf dom sg ab cut
  have est : ∀ᵐ s ∂volume.restrict (Icc a b),
      (Integrable (fun x => weight x * ∫ ω, max (E n s x ω) 0 ∂P) ∧
        ∀ᵐ x, Integrable (fun ω => max (E n s x ω) 0) P) ∧
      spatialError P E n s ≤ R*(∫ x, weight x) + K * L s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset sub bound,
      ae_restrict_of_ae_restrict_of_subset sub (ei n).2] with s hs bl ce
    have shifted : s-399*h ∈ Icc (a/400) b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have sh : h ≤ s-399*h := by linarith [hs.1]
    have hh : 402*h < s+2*h := by linarith [hs.1]
    let D := stepLoss P F Φ X Y k ρ n s
    have iD : Integrable (fun x => weight x * D x) :=
      (localDrop px py mx my mf dom sg hp hu hh).1
    have raw : ∀ᵐ x, Integrable (fun ω => max (E n s x ω) 0) P := by
      filter_upwards [ce] with x hx
      exact (integrable_condExp.congr hx.symm).pos_part
    have av : ∀ᵐ x, (∫ ω, max (E n s x ω) 0 ∂P) ≤ R + K * D x := by
      filter_upwards [bl,raw] with x bx ix
      obtain ⟨i,p⟩ := wx _ shifted _ hp sh x
      obtain ⟨j,q⟩ := wy _ shifted _ hp sh x
      have il := (pointDrop px py mx my mf dom hp hh k ρ x).1
      have e := integral_mono_ae ix (((i.add j).const_mul ε).add (il.const_mul K)) bx
      rw [integral_add' ((i.add j).const_mul ε) (il.const_mul K),integral_const_mul,
        integral_const_mul,integral_add' i j] at e
      refine e.trans (add_le_add_left ?_ _)
      exact (mul_le_mul_of_nonneg_left (add_le_add p q) he.le).trans_eq (by unfold R; ring)
    have ie := positiveIntegrable (E n s) D R K (ms s) iD av
    refine ⟨⟨ie,raw⟩,?_⟩
    have z := integral_mono_ae ie ((weight_integrable.const_mul R).add (iD.const_mul K))
      (av.mono fun x hx => (mul_le_mul_of_nonneg_left hx (iw x)).trans_eq
        (by simp only [Pi.add_apply]; ring))
    rw [integral_add' (weight_integrable.const_mul R) (iD.const_mul K),
        integral_const_mul,integral_const_mul] at z
    exact z
  have ci := integrable_const (μ := volume.restrict (Icc a b)) (R * ∫ x, weight x)
  have di := jl.const_mul K
  have ie := (ci.add di).mono' me.aestronglyMeasurable (est.mono fun s e =>
    (Real.norm_of_nonneg (pos s)).trans_le e.2)
  refine ⟨jl,est.mono fun _ e => e.1,ie,integral_nonneg pos,?_⟩
  have z := integral_mono_ae ie (ci.add di) (est.mono fun _ e => e.2)
  rw [integral_add' ci di,integral_const,smul_eq_mul,Measure.real,
    Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ab.le),
    integral_const_mul] at z
  exact z.trans_eq (by unfold R h; ring)

end Unified.Theory08
