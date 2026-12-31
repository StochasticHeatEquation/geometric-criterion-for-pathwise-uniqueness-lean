import Actual.EventWeight
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open TopologicalSpace ProbabilityTheory
variable {U E : Type*} [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure P] {G : Ω → U}

def Attached (P : Measure Ω) (hg : Measurable G) (K : Kernel U E) :=
  P.compProd (K.comap G hg)

instance attached_prob (P : Measure Ω) [IsProbabilityMeasure P] (hg : Measurable G)
    (K : Kernel U E) [IsMarkovKernel K] : IsProbabilityMeasure (Attached P hg K) := by
  unfold Attached
  infer_instance

omit [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U] [BorelSpace U] [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E] [BorelSpace E] in
theorem attached_fst (hg : Measurable G) (K : Kernel U E) [IsMarkovKernel K] :
    (Attached P hg K).map Prod.fst = P := Measure.fst_compProd _ _

omit [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U] [BorelSpace U] [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E] [BorelSpace E] in
theorem attached_map (hg : Measurable G) (K : Kernel U E) [IsMarkovKernel K] :
    (Attached P hg K).map (fun p => (G p.1,p.2)) = (P.map G).compProd K := by
  ext s hs
  unfold Attached
  have hm : Measurable (fun p : Ω × E => (G p.1,p.2)) := (hg.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  rfl

def meanTest (K : Kernel U E) (f : E →ᵇ ℝ) (u : U) := ∫ x, f x ∂K u

omit [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U] [BorelSpace U] [MetrizableSpace E] [SecondCountableTopology E] in
theorem meanTest_meas (K : Kernel U E) (f : E →ᵇ ℝ) : Measurable (meanTest K f) :=
  (f.continuous.stronglyMeasurable.integral_kernel (κ:=K)).measurable

omit [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U] [BorelSpace U] [MetrizableSpace E] [SecondCountableTopology E] in
theorem meanTest_bound (K : Kernel U E) [IsMarkovKernel K] (f : E →ᵇ ℝ) (u : U) :
    ‖meanTest K f u‖ ≤ ‖f‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_trans (integral_mono
    (f.integrable (K u)).norm (integrable_const ‖f‖) f.norm_coe_le_norm) ?_)
  simp

def multiply (h : U →ᵇ ℝ) (f : E →ᵇ ℝ) : U × E →ᵇ ℝ :=
  h.compContinuous ⟨Prod.fst,continuous_fst⟩ * f.compContinuous ⟨Prod.snd,continuous_snd⟩

omit [MetrizableSpace U] [SecondCountableTopology U] [MetrizableSpace E] in
theorem weak_test {X : ℕ → Ω → E} {ν : Measure (U × E)} [IsProbabilityMeasure ν]
    (law : TendstoInDistribution (fun n ω => (G ω,X n ω)) atTop id (fun _ => P) ν)
    (h : U →ᵇ ℝ) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, h (G ω) * f (X n ω) ∂P) atTop
      (𝓝 (∫ z, h z.1 * f z.2 ∂ν)) := by
  let w := multiply h f
  have h₀ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp law.tendsto w
  simp only [Measure.coe_toProbabilityMeasure,Measure.map_id,
    integral_map (law.forall_aemeasurable _) w.continuous.aestronglyMeasurable] at h₀
  exact h₀

omit [MetrizableSpace U] [SecondCountableTopology U] [MetrizableSpace E] in
theorem disintegrate_test {ν : Measure (U × E)} [IsProbabilityMeasure ν]
    (hg : Measurable G) (K : Kernel U E) [IsMarkovKernel K] (he : (P.map G).compProd K = ν)
    (h : U →ᵇ ℝ) (f : E →ᵇ ℝ) :
    (∫ z, h z.1 * f z.2 ∂ν) = ∫ ω, h (G ω) * meanTest K f (G ω) ∂P := by
  have : IsProbabilityMeasure (P.map G) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let w := multiply h f
  change (∫ z, w z ∂ν) = _
  rw [← he,Measure.integral_compProd (w.integrable _),
    integral_map hg.aemeasurable
      (φ:=G) (f:=fun u => ∫ x, w (u,x) ∂K u)
      (w.continuous.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  exact integral_const_mul (h (G ω)) (fun y => f y)

omit [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U] [BorelSpace U] [MetrizableSpace E] [SecondCountableTopology E] in
theorem attached_integral (hg : Measurable G) (K : Kernel U E) [IsMarkovKernel K]
    (f : E →ᵇ ℝ) {A : Set Ω} (ha : MeasurableSet A) :
    (∫ z in Prod.fst ⁻¹' A, f z.2 ∂Attached P hg K) = ∫ ω in A, meanTest K f (G ω) ∂P := by
  let w : Ω × E → ℝ := fun z => f z.2
  have hw : Integrable w (Attached P hg K) :=
    ((f.integrable ((Attached P hg K).map Prod.snd)).comp_measurable measurable_snd)
  have he : (Prod.fst ⁻¹' A : Set (Ω × E)) = A ×ˢ univ := by ext; simp
  rw [he]
  exact (Measure.setIntegral_compProd (κ:=K.comap G hg) (μ:=P) ha MeasurableSet.univ
    (f:=w) hw.integrableOn).trans (integral_congr_ae (ae_of_all _ fun ω => setIntegral_univ))

end SHEClosed.Actual.Tight
