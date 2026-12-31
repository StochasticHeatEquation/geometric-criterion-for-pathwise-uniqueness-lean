import CMWeightIdentity
import CMTiltCost

/-! Transfer almost sure section integrability as well as the
conditional bound. A zero Bochner integral of a nonintegrable
function cannot be used as a shortcut in the resulting estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
    {A : Type*} [MeasurableSpace A] {g : Ω → A}

open SHEUnified.Group11.Source (Z)
variable {q γ : ℝ} {u : (A × NoiseRecord) × Z → ℝ}

def usual (g : Ω → A) (u : (A × NoiseRecord) × Z → ℝ) (p : Ω × Z) : ℝ :=
  u ((g p.1,totalWhite W p.1),p.2)

def plusField (g : Ω → A) (B : NoiseSet) (u : (A × NoiseRecord) × Z → ℝ) (p : Ω × Z) : ℝ :=
  u ((g p.1,translate (unitCell B) (totalWhite W p.1)),p.2)

theorem section_set (mu : Measurable u) (q : ℝ) :
    MeasurableSet {a : A × NoiseRecord | Integrable (fun z => u (a,z)^q) boxLaw} := by
  have hm := Measurable.lintegral_prod_right' (ν:=boxLaw) (mu.pow_const q).enorm
  have h : MeasurableSet {a : A × NoiseRecord | (∫⁻ z, ‖u (a,z)^q‖ₑ ∂boxLaw) < ∞} :=
    measurableSet_lt hm measurable_const
  convert h using 1
  ext a
  have ma : Measurable (fun z : Z => u (a,z)^q) :=
    (mu.pow_const q).comp (measurable_const.prodMk measurable_id)
  exact ⟨fun h => h.2, fun h => ⟨ma.aestronglyMeasurable,h⟩⟩

theorem section_shift (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    (hg : Measurable[F 0] g) (mu : Measurable u)
    (hi : ∀ᵐ ω ∂P, Integrable (fun z => usual W g u (ω,z)^q) boxLaw) :
    ∀ᵐ ω ∂P, Integrable (fun z => plusField W g B u (ω,z)^q) boxLaw := by
  have mp : Measurable (rawPair W g) := (hg.mono (F.le 0) le_rfl).prodMk (total_meas W)
  have mt : Measurable (pushRecord (A:=A) B) := measurable_id.prodMap (measurable_translate _)
  have ha := (ae_map_iff mp.aemeasurable (section_set mu q)).mpr hi
  have hc : QuasiMeasurePreserving (pushRecord B) (P.map (rawPair W g)) (P.map (rawPair W g)) :=
    ⟨mt.aemeasurable,by rw [start_shift W B hB hg]; exact withDensity_absolutelyContinuous _ _⟩
  exact ae_of_ae_map mp.aemeasurable (hc.ae ha)

theorem section_less {v : Ω × Z → ℝ} (mv : Measurable v) (hv : ∀ p, 0 ≤ v p)
    (hg : 0 < γ) (hg' : γ < 1) (ω : Ω)
    (hi : Integrable (fun z => v (ω,z)^q) boxLaw) :
    Integrable (fun z => v (ω,z)^(γ*q)) boxLaw := by
  have mg : Measurable (fun z : Z => v (ω,z)^(γ*q)) :=
    (mv.pow_const (γ*q)).comp (measurable_const.prodMk measurable_id)
  refine ((integrable_const (1:ℝ)).add hi).mono' mg.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv _) _),mul_comm γ q,Real.rpow_mul (hv _)]
  simpa only [one_mul,Real.one_rpow,Pi.add_apply] using
    likelihood_product zero_lt_one (Real.rpow_nonneg (hv (ω,z)) q) hg hg'

end DotCM.Mix
#check @DotCM.Mix.section_set
#print axioms DotCM.Mix.section_set
#check @DotCM.Mix.section_shift
#print axioms DotCM.Mix.section_shift
#check @DotCM.Mix.section_less
#print axioms DotCM.Mix.section_less
