import Unified.Laplace30.Line34Observed
import Unified.MildFubiniSections

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12 Unified.Theory12.DC30
variable {C : Theory12.DC30.Strip} {A : Set ℝ} {I : ℝ≥0 → Ω → ℝ}

open Metric
/-- Recover both input and output as limits in their actual L² spaces.
We never assume samplewise continuity or countability of the sample sigma-algebra. -/
theorem section_approx {E : Type*} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (V : (ℝ × ℝ) × E → ℝ) (hm : Measurable V)
    (hv : Integrable (fun z => V z ^ 2) (volume.prod μ)) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ∃ (x : Lp ℝ 2 μ) (u : ℕ → Lp ℝ 2 μ),
      (⇑x =ᵐ[μ] fun z => V (p,z)) ∧ Tendsto u atTop (𝓝 x) ∧
      ∀ n, ⇑(u n) =ᵐ[μ] fun z => ⨍ q in closedBall p (Past.radius n), V (q,z) := by
  classical
  obtain ⟨s,hs,ms,ns⟩ := exists_measurable_superset_of_null (ae_iff.mp hv.prod_right_ae)
  let W := (Prod.fst ⁻¹' sᶜ).indicator V
  have mw : Measurable W := hm.indicator (measurable_fst ms.compl)
  have eq : ∀ᵐ p ∂volume, ∀ z, W (p,z) = V (p,z) := by
    have he : ∀ᵐ p ∂volume, p ∉ s := ae_iff.mpr (by simpa using ns)
    filter_upwards [he] with p hp z
    simp [W,hp]
  have hw (p) : MemLp (fun z => W (p,z)) 2 μ := by
    by_cases h : p ∈ s
    · simp [W,h]
    · have hg : Integrable (fun z => V (p,z) ^ 2) μ := by
        by_contra hn
        exact h (hs hn)
      apply (memLp_two_iff_integrable_sq ((mw.comp (measurable_const.prodMk
        measurable_id)).aestronglyMeasurable)).mpr
      simpa [W,h] using hg
  let X := fun p => (hw p).toLp _
  have sm : StronglyMeasurable X := Parametric.sections mw hw
  have hx (p) : ⇑(X p) =ᵐ[μ] fun z => W (p,z) := (hw p).coeFn_toLp
  have hi : MemLp X 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm sm.aestronglyMeasurable).mpr
    refine hv.integral_prod_left.congr ?_
    filter_upwards [eq] with p hp
    simp only [lp_square]
    apply integral_congr_ae
    filter_upwards [hx p] with z hz
    simp [hz,hp]
  have hl := hi.locallyIntegrable (by norm_num)
  have ht : Tendsto Past.radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall Past.radius_pos⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hl 1,eq] with p hp he
  refine ⟨X p,(fun n => ⨍ q in closedBall p (Past.radius n), X q),
    (hx p).trans (Eventually.of_forall he),hp (fun _ => p) Past.radius ht
      (Eventually.of_forall fun n => mem_closedBall_self (by simpa using (Past.radius_pos n).le)),?_⟩
  intro n
  let B := closedBall p (Past.radius n)
  have hb : IntegrableOn X B := hl.integrableOn_isCompact (isCompact_closedBall _ _)
  have hi' := Parametric.integral_ae (X:=X) hb mw (fun q => (hx q).symm)
  simp only [setAverage_eq]
  filter_upwards [Lp.coeFn_smul ((volume.real B)⁻¹) (∫ q in B, X q),hi'] with z hz hq
  rw [hz,Pi.smul_apply,← hq]
  apply congrArg (fun t : ℝ => (volume.real B)⁻¹ • t)
  exact integral_congr_ae (ae_restrict_of_ae (eq.mono fun q h => h z))

def ball34 (p : ℝ × ℝ) (n : ℕ) : Conv.Space :=
  (volume.real (closedBall p (Past.radius n)))⁻¹ • Past.ballTest n p

theorem ball34_inner (p : ℝ × ℝ) (n : ℕ) (x : Conv.Space) :
    ⟪ball34 p n,x⟫ = ⨍ q in closedBall p (Past.radius n), x q := by
  rw [ball34,Past.ballTest,real_inner_smul_left,L2.inner_indicatorConstLp_one,setAverage_eq,
    smul_eq_mul]

theorem inside {p : ℝ × ℝ} (h : p ∈ slab T) :
    ∀ᶠ n in atTop, closedBall p (Past.radius n) ⊆ slab T := by
  have ho : IsOpen (slab T) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds h)
  have ht : Tendsto Past.radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
  exact (closedBall_subset_closedBall hn.le).trans hr'

end Unified.Laplace30.DualOrder.Line34
end
