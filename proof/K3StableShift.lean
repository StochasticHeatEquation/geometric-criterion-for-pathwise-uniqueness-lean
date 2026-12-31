import K3BandDrift
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory10 Group13.Band
namespace SHEUnified.K3.Cut

theorem debt_time (a : Index) (b d : ℝ≥0) (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Continuous f) (sf : HasCompactSupport f) (nf : ∀ x, 0 ≤ f x)
    (H : ℝ≥0 × ℝ → ℝ) (mh : Measurable H)
    (ih : Integrable (fun p => (f p.2 / (d:ℝ)) • H p) (base b d)) (t : ℝ≥0) :
    debt (remove a b d hd hf sf nf) (fun p => p.2.2 • H (p.1,p.2.1)) t =
      ∫ p in {q : ℝ≥0 × ℝ | q.1 ≤ t}, (f p.2 / (d:ℝ)) • H p ∂base b d := by
  let E := {q : ℝ≥0 × ℝ | q.1 ≤ t}
  have me : MeasurableSet E := measurable_fst measurableSet_Iic
  have ip : Integrable (fun p => (f p.2 / (d:ℝ)) • E.indicator H p) (base b d) := by
    apply (ih.indicator me).congr
    filter_upwards with p
    by_cases h : p ∈ E <;> simp [h]
  have e := (band_compensator a b d hd hf sf nf _ (mh.indicator me) ip).2
  rw [debt,← integral_indicator (show MeasurableSet {p : Point | p.1 ≤ t} from
    measurable_fst measurableSet_Iic),← integral_indicator me]
  refine Eq.trans ?_ (e.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    by_cases h : p.1 ≤ t
    · rw [indicator_of_mem (show p ∈ {p : Point | p.1 ≤ t} from h),
        indicator_of_mem (show (p.1,p.2.1) ∈ E from h)]
    · rw [indicator_of_notMem (show p ∉ {p : Point | p.1 ≤ t} from h),
        indicator_of_notMem (show (p.1,p.2.1) ∉ E from h),smul_zero]
  · apply integral_congr_ae
    filter_upwards with p
    by_cases h : p ∈ E <;> simp [h]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

theorem stable_shift (b d : ℝ≥0) (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Continuous f) (sf : HasCompactSupport f) (nf : ∀ x, 0 ≤ f x) :
    let B := remove a b d hd hf sf nf
    let Q := P[|absent D B]
    ∃ _p : IsProbabilityMeasure Q, ∃ R : Restricted a B.carrierᶜ Q F, R.N = D.N ∧
    ∀ (H : Ω → ℝ≥0 × ℝ → ℝ) (_ : ∀ ω, Measurable (H ω))
      (_ : ∀ᵐ ω ∂Q, Integrable (fun p => (f p.2 / (d:ℝ)) • H ω p) (base b d))
      (k : Ω × Point → ℝ)
      (_ : ∀ ω p, p ∉ B.carrier → k (ω,p) = p.2.2 • H ω (p.1,p.2.1))
      (I J : ℝ≥0 → Ω → ℝ),
      IsIntegral D (fun ω p => p.2.2 • H ω (p.1,p.2.1)) I →
      R.Integral k J →
      ∀ᵐ ω ∂Q, ∀ t, I t ω = J t ω -
        ∫ p in {q : ℝ≥0 × ℝ | q.1 ≤ t}, (f p.2 / (d:ℝ)) • H ω p ∂base b d := by
  intro B Q
  obtain ⟨p,R,hR⟩ := driver_exists D B
  refine ⟨p,R,hR,?_⟩
  intro H mh ih k hk I J hi hj
  let g := fun z : Ω × Point => z.2.2.2 • H z.1 (z.2.1,z.2.2.1)
  have mg : ∀ ω, Measurable (fun p => g (ω,p)) :=
    fun ω => measurable_snd.snd.smul ((mh ω).comp (measurable_fst.prodMk measurable_snd.fst))
  have ig : ∀ᵐ ω ∂Q, IntegrableOn (fun p => g (ω,p)) B.carrier (intensity a) :=
    ih.mono fun ω h => (band_compensator a b d hd hf sf nf _ (mh ω) h).1
  have e := compensated_all D B (Q:=Q) cond_absolutelyContinuous
    (ae_cond_mem (μ:=P) (absent_meas D B)) R hR mg hk ig hi hj
  filter_upwards [e,ih] with ω h hω
  intro t
  exact (h t).trans (congrArg (J t ω - ·) (debt_time a b d hd hf sf nf _ (mh ω) hω t))

#print axioms debt_time
#print axioms stable_shift
end SHEUnified.K3.Cut