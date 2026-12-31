import Unified.Local16.VectorPair

/-! Projection after localization. The common event below works for all
continuous linear tests, so it can also be used at countably many cutoffs. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}
  {K : Ω × Point → E} {L M : ℝ≥0 → Ω → E} {T : ℝ≥0}

def primitives (c : Control a) (D : MarkedPRM a P F) (l : ℝ) (u : Paths.Field Ω)
    (H : Ω × Point → E) (n : ℕ) :=
  Vector.compensated a D.N (fun z => 1+c.field l u z) (Vector.thin a H n)

theorem project (h : Vector.Pred F H) (k : Vector.Pred F K)
    (hL : Vector.Converges (c.law D hl hu hb T) T (c.primitives D l u H) L)
    (hM : Vector.Converges (c.law D hl hu hb T) T (c.primitives D l u K) M) :
    ∀ᵐ ω ∂c.law D hl hu hb T, ∀ t ≤ T, ∀ R : E →L[ℝ] E,
      (∀ p : Point, 0 < p.1 → p.1 ≤ t →
        H (ω,p) = K (ω,p) ∨ (R (H (ω,p)) = 0 ∧ R (K (ω,p)) = 0)) →
      R (L t ω) = R (M t ω) := by
  let Q := c.law D hl hu hb T
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  obtain ⟨φ,_,hφ⟩ := Vector.pair_limit hL hM
  have hi {U : Ω × Point → E} (hp : Vector.Pred F U) (n : ℕ) :=
    c.vector_one D hl hu hb (Vector.thin_pred a hp n) T
      (Vector.one_of_dom (Vector.thin_pred a hp n) ((Vector.thin_approx a hp).finite n)
        (fun z => le_abs_self _) T)
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [hφ,ae_all_iff.mpr (hi h),ae_all_iff.mpr (hi k),
    (c.law_ae D hl hu hb T).mpr hz] with ω hw hx hy h₀ t ht R he
  refine tendsto_nhds_unique (((R.continuous.tendsto _).comp (hw t ht).1).congr ?_)
    ((R.continuous.tendsto _).comp (hw t ht).2)
  intro n
  have hs : before t ⊆ before T := fun _ hp => le_trans hp ht
  have hd (p : Point) (hp : p ∈ before t) (hp' : 0 < p.1) :
      R (Vector.thin a H (φ n) (ω,p)) = R (Vector.thin a K (φ n) (ω,p)) := by
    rcases he p hp' hp with e | ⟨e,f⟩
    · have hh : H (ω,p) = K (ω,p) := e
      unfold Vector.thin
      by_cases hm : p ∈ (exhaustion a (φ n)).carrier ∧ ‖H (ω,p)‖ ≤ (φ n:ℝ)
      · have hm' : p ∈ (exhaustion a (φ n)).carrier ∧ ‖K (ω,p)‖ ≤ (φ n:ℝ) := by rwa [← hh]
        rw [indicator_of_mem hm,indicator_of_mem hm',hh]
      · have hm' : ¬ (p ∈ (exhaustion a (φ n)).carrier ∧ ‖K (ω,p)‖ ≤ (φ n:ℝ)) := by rwa [← hh]
        rw [indicator_of_notMem hm,indicator_of_notMem hm']
    · rcases Vector.thin_cases a H (φ n) (ω,p) with u|u <;>
        rcases Vector.thin_cases a K (φ n) (ω,p) with v|v <;> simp [u,v,e,f]
  simp only [Function.comp_apply,primitives,Vector.compensated,map_sub]
  rw [← R.integral_comp_comm ((hx (φ n)).1.mono_set hs),
    ← R.integral_comp_comm ((hy (φ n)).1.mono_set hs),
    ← R.integral_comp_comm ((hx (φ n)).2.mono_set hs),
    ← R.integral_comp_comm ((hy (φ n)).2.mono_set hs)]
  refine congrArg₂ (· - ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [ae_restrict_mem (before_meas t),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h₀)] with p hp hp'
    exact hd p hp (pos_of_ne_zero hp')
  · filter_upwards [ae_restrict_mem (before_meas t),ae_restrict_of_ae (no_fixed_time a 0)]
      with p hp hp'
    rw [map_smul,map_smul,hd p hp (pos_of_ne_zero hp')]

end Unified.Local16.Control
