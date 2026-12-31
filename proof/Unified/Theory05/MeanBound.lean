import Unified.Theory05.MeanStop
import Unified.Theory05.MeanDrift
import Unified.Theory05.MeanReverse

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω} {F : Filtration ℝ≥0 m}
namespace Mean
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
  {f : ℝ →ᵇ ℝ} {T : ℝ≥0}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [F.IsRightContinuous]
  [F.IsComplete P] [F.IsComplete Q] {W : WhiteNoise P F} (V : WhiteNoise Q F)
  {A : ℝ → ℝ} {N K : ℝ} {δ : ℝ≥0}

theorem bound (reg : ContinuousEnergy F P) (hQ : Q ≪ P)
    (hv : V.value = Noise.value W (kernel A u γ N δ))
    (ha : Continuous A) (hs : HasCompactSupport A)
    (hA : ∀ x, |A x| ≤ K) (hd : 0 < δ) (ht : T ≤ δ)
    (hf : Integrable f) (hp : ∀ x, 0 ≤ f x)
    (sol : Gaussian.Solution W γ μ X u) :
    Integrable (fun ω => pair (X T ω) f) Q ∧
      (∫ ω, pair (X T ω) f ∂Q) ≤ Real.exp K * pair μ (heat f T) := by
  have hg := backward_good T T f
  have ph : PredictableField F (test γ u T f) :=
    Gaussian.predictable_integrand sol.paths.predictable γ hg.1
  have lh := sol.testLocal hg
  let lq : LocallySquareIntegrable Q (test γ u T f) := fun t => (lh t).filter_mono hQ.ae_le
  let M := fun t ω => Real.sqrt 2 * localIntegral V ph lq t ω
  have hm (n) : Martingale (stoppedProcess M (energyStop (test γ u T f) n)) F Q :=
    ((localIntegral_spec V ph lq).2.2.2.2 n).smul (Real.sqrt 2)
  have hc (ω) : Continuous fun t => M t ω :=
    continuous_const.mul ((localIntegral_spec V ph lq).1.1 ω)
  have hz : M 0 = 0 := by
    funext ω
    simp only [M,(localIntegral_spec V ph lq).2.1,Pi.zero_apply,mul_zero]
  have hk : 0 ≤ K := (abs_nonneg _).trans (hA 0)
  have hd' : 0 < (δ:ℝ) := NNReal.coe_pos.mpr hd
  have hb := drift_bound sol hA hd ht hf hp N
  have hi := local_shift W V reg hQ hv (kernel_pred ha.measurable sol.paths.predictable γ N δ)
    (kernel_local P ha hs u sol.admissible.2.le N δ) ph lh
  have hy : ∀ᵐ ω ∂Q, Continuous (fun t => flow sol T f t ω) ∧
      Below (flow sol T f) M (K / (δ:ℝ)) (pair μ (heat f T)) T ω := by
    filter_upwards [hi.2.2,hb.filter_mono hQ.ae_le,(flow_nonneg sol hf hp T).filter_mono hQ.ae_le]
      with ω hw h1 h2
    refine ⟨flow_cont sol T f ω,fun t hu => ⟨h2 t hu,?_⟩⟩
    have h3 := h1 t hu (hw.2 t).1
    change pair μ (heat f T) + sol.noise t (backward T T f) ω ≤ _
    rw [Solution.noise,dite_eq_left hg,(hw.2 t).2,mul_add,← add_assoc]
    exact add_le_add le_rfl h3
  have hmeas : Measurable (flow sol T f T) :=
    measurable_const.add ((sol.noise_adapted hg T).mono (F.le T) le_rfl)
  obtain ⟨hj,he⟩ := estimate hi.2.1 hm hc hz (div_nonneg hk hd'.le) hy hmeas.aestronglyMeasurable
  have heq : flow sol T f T =ᵐ[Q] fun ω => pair (X T ω) f := by
    filter_upwards [(read_back sol hf (le_refl T)).filter_mono hQ.ae_le] with ω h
    simpa only [sub_self,show heat f 0 = f from funext (heat_zero f)] using h
  refine ⟨hj.congr heq,?_⟩
  rw [← integral_congr_ae heq]
  apply he.trans
  have h0 : 0 ≤ pair μ (heat f T) := integral_nonneg fun _ => integral_nonneg fun _ => hp _
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) h0
  calc
    K / (δ:ℝ) * T ≤ K / (δ:ℝ) * δ :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (div_nonneg hk hd'.le)
    _ = K := div_mul_cancel₀ _ hd'.ne'

theorem of_tilted (reg : ContinuousEnergy F P) (hQ : Q ≪ P) (hP : P ≪ Q)
    (hv : V.value = Noise.value W (kernel A u γ N δ))
    (ha : Continuous A) (hs : HasCompactSupport A)
    (hγ : 1 / (2:ℝ) ≤ γ ∧ γ < 1) (hne : μ ≠ 0)
    (path : Paths.PathData Q F 2 μ X u)
    (hw : ∀ g hg, Tilted V γ μ X u path.predictable A N δ g hg)
    (hA : ∀ x, |A x| ≤ K) (hd : 0 < δ) (ht : T ≤ δ)
    (hf : Integrable f) (hp : ∀ x, 0 ≤ f x) :
    Integrable (fun ω => pair (X T ω) f) Q ∧
      (∫ ω, pair (X T ω) f ∂Q) ≤ Real.exp K * pair μ (heat f T) :=
  bound V reg hQ hv ha hs hA hd ht hf hp
    (recover W V reg hQ hP hv ha hs hγ hne path hw)

end Mean
end Theory05.Walsh.Shift
