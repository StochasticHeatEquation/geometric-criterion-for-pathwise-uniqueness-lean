import Unified.L15Boundary.PairMoment
import FarOriginal

/-! From the independently checked L09 data to endpoint estimates.
The probability of success in Realizes uses a nonnegative conditional
expectation. The grid sum uses a real Bochner conditional expectation.
Their equality here is proved on every measurable past event. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive
universe u w v

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h β : ℝ}

/-- Nonnegative bounded success variables need no additional real-valued
conditional probability bound. -/
theorem real_success_iff {G : MeasurableSpace Ω} (hg : G ≤ m)
    {I : Ω → ℝ} (mi : Measurable[m] I) (bi : ∀ᵐ z ∂P, 0 ≤ I z ∧ I z ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) :
    (condLExp G P (FarPair.pos I) ≤ᵐ[P] fun _ => ENNReal.ofReal b) ↔
      (∀ᵐ z ∂P, P[I | G] z ≤ b) := by
  have ii : Integrable I P :=
    (integrable_const (μ := P) (1:ℝ)).mono' mi.aestronglyMeasurable
      (bi.mono fun _ e => (Real.norm_of_nonneg e.1).le.trans e.2)
  have ni : 0 ≤ᵐ[P] I := bi.mono fun _ e => e.1
  have nc : 0 ≤ᵐ[P] P[I | G] := condExp_nonneg ni
  have ic : Integrable (P[I | G]) P := integrable_condExp
  have mc : Measurable[G] (P[I | G]) := stronglyMeasurable_condExp.measurable
  have eq : (fun z => ENNReal.ofReal (P[I | G] z)) =ᵐ[P]
      condLExp G P (FarPair.pos I) := by
    apply ae_eq_condLExp hg P _ mc.ennreal_ofReal
    intro A ha
    change (∫⁻ z in A, ENNReal.ofReal (P[I | G] z) ∂P) =
      ∫⁻ z in A, ENNReal.ofReal (I z) ∂P
    rw [← ofReal_integral_eq_lintegral_ofReal ic.integrableOn (ae_restrict_of_ae nc),
      ← ofReal_integral_eq_lintegral_ofReal ii.integrableOn (ae_restrict_of_ae ni),
      setIntegral_condExp hg ii ha]
  constructor
  · intro prob
    filter_upwards [eq,prob] with z e l
    exact (ENNReal.ofReal_le_ofReal_iff hb).mp (e.trans_le l)
  · intro prob
    filter_upwards [eq,prob] with z e l
    exact e.symm.trans_le (ENNReal.ofReal_le_ofReal l)

/-- The left endpoint r is included even for an irregular schedule.
The diagonal identity is FarPair.survival_diag. -/
theorem survival_outside {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ}
    {W : ℝ≥0 → Ξ → ℝ} {J : ℝ≥0 → Set ℝ} {t r v : ℝ≥0} {x y : ℝ}
    (sc : FarPair.Schedule Ξ Q W t x J) (hrv : r ≤ v) (hy : y ∉ J r) :
    FarPair.survival Q W J r v y = 0 := by
  have eq : {z | ∀ u ∈ Icc r v, y + W (u-r) z ∈ J u} =ᵐ[Q] (∅ : Set Ξ) := by
    filter_upwards [sc.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with z hz
    have no : ¬ (∀ u ∈ Icc r v, y + W (u-r) z ∈ J u) := by
      intro all
      exact hy (by simpa [hz] using all r ⟨le_rfl,hrv⟩)
    exact ⟨no,False.elim⟩
  unfold FarPair.survival Measure.real
  rw [measure_congr eq]
  simp

theorem label_indicator (e : FarPair.Label P F q H a K C c h) :
    ∀ᵐ z ∂P, 0 ≤ e.I z ∧ e.I z ≤ 1 := by
  filter_upwards [e.ib] with z hz
  rcases hz with hz | hz <;> rw [hz] <;> norm_num

theorem label_success (e : FarPair.Label P F q H a K C c h)
    (supplied : FarPair.Supplied.{w,u} e) (hh : 0 < h) (hC : 0 < C) :
    ∀ᵐ z ∂P, P[e.I | F e.t] z ≤ C * h^a := by
  obtain ⟨Ξ,mΞ,Q,ip,W,μ,actual⟩ := supplied
  exact (real_success_iff (F.le e.t) e.im (label_indicator e)
    (show 0 ≤ C * h^a by positivity)).mp actual.successProb

/-- Both endpoints lie on the label's original closed martingale interval. -/
theorem label_mart (e : FarPair.Label P F q H a K C c h) :
    P[e.M 2 | F e.t] =ᵐ[P] e.M e.t := by
  let l : Icc e.t (2:ℝ≥0) := ⟨e.t,le_rfl,e.time⟩
  let r : Icc e.t (2:ℝ≥0) := ⟨2,e.time,le_rfl⟩
  exact e.mart.condExp_ae_eq (show l ≤ r from e.time)

variable {ι : Type v} [Fintype ι] {t x : ι → ℝ}

theorem label_inputs (d : ι → FarPair.Label P F q H a K C c h)
    (hh : 0 < h) (hC : 0 < C) (ht : ∀ i, ((d i).t : ℝ) = t i)
    (supplied : ∀ i, FarPair.Supplied.{w,u} (d i))
    (balls : ∀ i R, Real.sqrt h ≤ R → R ≤ 2 → ∀ᵐ z ∂P,
      (∑ j, if distance t x i j ≤ R then (d j).w z else 0) ≤ C * R^β) :
    Inputs P F h (h^a) C β t x (fun i => (d i).w)
      (fun i => (d i).I) (fun i => (d i).M) := by
  have et (i) : (t i).toNNReal = (d i).t := by rw [← ht i, Real.toNNReal_coe]
  refine ⟨?_,fun i => (d i).wb,balls,fun i => (d i).im,
    fun i => label_indicator (d i),?_,?_,?_,?_,?_⟩
  · intro i
    rw [et i]
    exact (d i).wm
  · intro i
    rw [et i]
    exact label_success (d i) (supplied i) hh hC
  · exact fun i => (d i).mart.integrable ⟨2,(d i).time,le_rfl⟩
  · exact fun i => (d i).mn 2 ⟨(d i).time,le_rfl⟩
  · intro i
    rw [et i]
    exact (d i).start
  · intro i
    rw [et i]
    exact label_mart (d i)

end SHEUnified.PairFive
