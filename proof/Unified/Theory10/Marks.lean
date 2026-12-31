import Unified.Theory10.Tail
import Unified.BridgeCompensated
import SheTheorem.PredictableRead

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {H : Ω → ℝ≥0 × ℝ → ℝ}

def markPart (T : ℝ≥0) (U V : Set ℝ) (H : Ω → ℝ≥0 × ℝ → ℝ) (z : Ω × Point) : ℝ :=
  (Ioc 0 T ×ˢ U ×ˢ V).indicator (fun p : Point => p.2.2 * H z.1 (p.1,p.2.1)) z.2

def testPred (F : Filtration ℝ≥0 m) (H : Ω → ℝ≥0 × ℝ → ℝ) : Prop :=
  MarkedPredictable F (fun z => H z.1 (z.2.1,z.2.2.1))

def testSquare (P : Measure Ω) (T : ℝ≥0) (U : Set ℝ) (H : Ω → ℝ≥0 × ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, MemLp (H ω) 2 (timeSpace.restrict (Ioc 0 T ×ˢ U))

include hu in
theorem part_pred {V : Set ℝ} (hv : MeasurableSet V) (h : testPred F H) :
    MarkedPredictable F (markPart T U V H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  have he := (ht.prodMk measurable_snd) ((show MeasurableSet (Ioc 0 T) from measurableSet_Ioc).prod (hu.prod hv))
  have hz : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.2) :=
    measurable_snd.comp measurable_snd
  exact (hz.mul (show Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ =>
    H p.1.2 (p.1.1,p.2.1)) from h)).indicator he

include hu hm in
theorem small_energy (a : Index) (f : ℝ≥0 × ℝ → ℝ)
    (hf : MemLp f 2 (timeSpace.restrict (Ioc 0 T ×ˢ U))) :
    Integrable (fun p => (markPart T U (Ioc 0 M) (fun _ : Unit => f) ((),p)) ^ 2)
      (intensity a) := by
  let μ := ((volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)).restrict (Ioc 0 T)
  let ν := (volume : Measure ℝ).restrict U
  let ρ := (marks a).restrict (Ioc 0 M)
  have he : timeSpace.restrict (Ioc 0 T ×ˢ U) = μ.prod ν := (Measure.prod_restrict _ _).symm
  rw [he] at hf
  have hz : Integrable (fun z => z ^ 2) ρ :=
    (small_square a (show 0 < M + 1 by positivity)).mono_set
      (fun _ hp => ⟨hp.1,lt_of_le_of_lt hp.2 (lt_add_one _)⟩)
  let S := Ioc 0 T ×ˢ U ×ˢ Ioc 0 M
  let Z := fun p : Point => p.2.2 ^ 2 * f (p.1,p.2.1) ^ 2
  have he' : (intensity a).restrict S = μ.prod (ν.prod ρ) := by
    unfold μ ν ρ
    rw [Measure.prod_restrict U,Measure.prod_restrict]
    rfl
  have hi : IntegrableOn Z S (intensity a) := by
    rw [IntegrableOn,he']
    exact ((measurePreserving_prodAssoc μ ν ρ).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).mp (hz.smul_prod hf.integrable_sq).swap
  refine ((integrable_indicator_iff (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))).mpr hi).congr ?_
  filter_upwards with p
  by_cases hp : p ∈ S
  · change S.indicator Z p = (S.indicator (fun q => q.2.2 * f (q.1,q.2.1)) p) ^ 2
    rw [indicator_of_mem hp,indicator_of_mem hp,mul_pow]
  · change S.indicator Z p = (S.indicator (fun q => q.2.2 * f (q.1,q.2.1)) p) ^ 2
    rw [indicator_of_notMem hp,indicator_of_notMem hp]
    norm_num

include hu hm in
theorem small_local [F.IsRightContinuous] (h : testPred F H) (hf : testSquare P T U H)
    (a : Index) : Nonempty (Localization a P F (markPart T U (Ioc 0 M) H)) := by
  refine Localization.nonempty_of_finite_on_horizon (part_pred hu measurableSet_Ioc h) ?_
  intro s
  filter_upwards [hf] with ω hw
  have hi := (small_energy hu hm a _ hw).integrableOn (s := {q : Point | q.1 ≤ s})
  have he := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at he
  simp only [Real.eNorm_eq_ofReal_abs,abs_pow,ENNReal.ofReal_pow (abs_nonneg _)] at he ⊢
  exact he

omit [IsProbabilityMeasure P] in
include hu hb hm in
theorem large_local (hf : testSquare P T U H) (a : Index) :
    LocalOne a P (markPart T U (Ioi M) H) := by
  intro t
  filter_upwards [hf] with ω hw
  have hi := (integrable_indicator_iff (upperBand a T hu hb hm).measurable).mpr
    (tail_integral hu hb hm a T _ hw).1
  exact (hi.integrableOn (s := {q : Point | q.1 ≤ t})).hasFiniteIntegral

end Unified.Theory10
