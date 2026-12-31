import SHEUnified.ZoomAccessTheorem
import SHEUnified.ZoomPropagation
import Unified.Local17.KernelScale
import Unified.Local17.JointScale
import Unified.Local18.BoxAccess
import Unified.ClockCutoff

/- The only spectral estimate used below is the original wide-box return.
   The composition and the fixed-ratio access are on the same physical law. -/
open MeasureTheory ProbabilityTheory Set Unified SheTheorem
open Unified.Local17 Unified.Local17.Physical
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Unified.DotTakeover.Zoom
universe v

def inside (L ε : ℝ) : Set FM := {ν | L⁻¹ < moment ν 1 ∧ moment ν 128 < L - 2*ε}

theorem inside_meas (L ε : ℝ) : MeasurableSet (inside L ε) :=
  (measurableSet_lt measurable_const (moment_meas zero_lt_one)).inter
    (measurableSet_lt (moment_meas (by norm_num : (0:ℝ) < 128)) measurable_const)

theorem box_meas (M : ℝ) : MeasurableSet (Local18.box M) :=
  (measurableSet_le measurable_const (moment_meas zero_lt_one)).inter
    (measurableSet_le (moment_meas (by norm_num : (0:ℝ) < 128)) measurable_const)

/-- Definitional match with BoxTail.box_return_from_spectral, including its infimum. -/
def WideReturn (K : Law) (k ρ : ℝ) : Prop :=
  ∀ {A : ℝ}, 0 < A → (Local18.box A).Nonempty →
  ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ u ∈ Ioc (0:ℝ) 1,
    d*u^ρ ≤ sInf ((fun μ => readQ K focus k u
      ((Local18.box M).indicator fun _ => (1:ℝ)) μ) '' Local18.box A)

theorem full_prob (K : Law) [∀ t, IsMarkovKernel (K t)] (k u : ℝ) (μ : FM) :
    IsProbabilityMeasure (full K k u μ) := by
  rw [full, Kernel.map_apply _ (focus_meas _ _ _)]
  exact (Measure.isProbabilityMeasure_map_iff (focus_meas _ _ _).aemeasurable).mpr inferInstance

theorem wide_each {K : Law} [∀ t, IsMarkovKernel (K t)] {k ρ A : ℝ}
    (wide : WideReturn K k ρ) (ha : 0 < A) (ne : (Local18.box A).Nonempty) :
    ∃ M d : ℝ, 0 < M ∧ 0 < d ∧ ∀ u ∈ Ioc (0:ℝ) 1, ∀ μ ∈ Local18.box A,
      d*u^ρ ≤ (full K k u μ).real (Local18.box M) := by
  obtain ⟨M,d,hm,hd,lo⟩ := wide ha ne
  refine ⟨M,d,hm,hd,fun u hu μ hμ => ?_⟩
  have e (ν : FM) : readQ K focus k u ((Local18.box M).indicator fun _ => (1:ℝ)) ν =
      (full K k u ν).real (Local18.box M) := by
    rw [← full_read (measurable_const.indicator (box_meas M)), act,
      integral_indicator (box_meas M), setIntegral_const, smul_eq_mul, mul_one]
  have h := lo u hu
  simp_rw [e] at h
  refine h.trans (csInf_le ?_ ⟨μ,hμ,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨ν,_,rfl⟩
  exact measureReal_nonneg

theorem two_stage {P Q : Kernel FM FM} {A B : Set FM} (μ : FM)
    [IsProbabilityMeasure (P μ)] [∀ ν, IsProbabilityMeasure (Q ν)]
    [IsProbabilityMeasure ((Q ∘ₖ P) μ)] (ma : MeasurableSet A) (mb : MeasurableSet B)
    {p : ℝ} (lower : ∀ ν ∈ A, p ≤ (Q ν).real B) :
    p * (P μ).real A ≤ ((Q ∘ₖ P) μ).real B := by
  let f := B.indicator (fun _ => (1:ℝ))
  have fi : Integrable f ((Q ∘ₖ P) μ) := (integrable_const _).indicator mb
  have read (R : Measure FM) [IsProbabilityMeasure R] :
      (∫ x, f x ∂R) = R.real B := by
    rw [show f = B.indicator (fun _ => (1:ℝ)) from rfl, integral_indicator mb,
      setIntegral_const, smul_eq_mul, mul_one]
  rw [← read, Kernel.integral_comp fi]
  calc
    _ = ∫ ν, A.indicator (fun _ => p) ν ∂P μ := by
      rw [integral_indicator ma, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine integral_mono ((integrable_const _).indicator ma) fi.integral_comp ?_
      intro ν
      change A.indicator (fun _ => p) ν ≤ ∫ x, f x ∂Q ν
      rw [read]
      by_cases hν : ν ∈ A
      · rw [indicator_of_mem hν]
        exact lower ν hν
      rw [indicator_of_notMem hν]
      exact measureReal_nonneg

def atom : FM := ⟨Measure.dirac (0:ℝ),inferInstance⟩

theorem atom_read (t : ℝ) : moment atom t = heatKernel t 0 := by
  change (∫ x, heatKernel t x ∂Measure.dirac (0:ℝ)) = _
  rw [integral_dirac]

def narrow (x : ℝ) := Clock.bump x * heatKernel 1 x

theorem narrow_test : Gaussian.IsTest narrow := by
  have hk : ContDiff ℝ ∞ (heatKernel 1) := by
    unfold heatKernel
    simp only [ite_eq_left zero_lt_one]
    fun_prop
  exact ⟨Clock.bump.contDiff.mul hk, Clock.bump.hasCompactSupport.mul_right (f' := heatKernel 1)⟩

theorem narrow_atom : Gaussian.pair atom narrow = heatKernel 1 0 := by
  change (∫ x, narrow x ∂Measure.dirac (0:ℝ)) = _
  rw [integral_dirac,narrow,Clock.bump.one_of_mem_closedBall (by simp [Clock.bump]),one_mul]

theorem strict_access {K : Law} {α γ c L ε M : ℝ} (a : actualLaw.{v} K α γ)
    (hc : c ∈ Ioo (0:ℝ) (1/16)) (hm : 0 < M)
    (hz : L⁻¹ < heatKernel 1 0) (hy : heatKernel 128 0 < L - 2*ε) :
    ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ Local18.box M,
      p ≤ (full K (powerIndex α γ) c μ).real (inside L ε) := by
  rcases (Local18.box M).eq_empty_or_nonempty with e | ne
  · exact ⟨1,one_pos,by simp [e]⟩
  have nz : atom ≠ 0 := by
    intro e
    have h := atom_read 1
    rw [e,Unified.Local17.Physical.moment_zero] at h
    exact (heatKernel_pos zero_lt_one 0).ne h
  have h := SHEUnified.ZoomAccess.zoom_access_of_subset (m:=1) a hc hm ne atom nz
    (fun _ => narrow) (fun _ => narrow_test) (L-2*ε-heatKernel 128 0) (sub_pos.mpr hy)
    (fun _ => heatKernel 1 0 - L⁻¹) (fun _ => sub_pos.mpr hz) (inside L ε)
  have sub : {ν : FM | |Local18.moment ν 128 - Local18.moment atom 128| <
      L - 2*ε - heatKernel 128 0 ∧ ∀ _ : Fin 1,
      |Gaussian.pair ν narrow - Gaussian.pair atom narrow| < heatKernel 1 0 - L⁻¹}
      ⊆ inside L ε := by
    intro ν hν
    have lo := (abs_lt.mp (hν.2 0)).1
    rw [narrow_atom] at lo
    have hi := (abs_lt.mp hν.1).2
    change moment ν 128 - moment atom 128 < _ at hi
    rw [atom_read] at hi
    have cmp : Gaussian.pair ν narrow ≤ moment ν 1 :=
      integral_mono (narrow_test.1.continuous.integrable_of_hasCompactSupport narrow_test.2)
        (moment_int ν zero_lt_one) (show narrow ≤ heatKernel 1 from fun _ =>
          mul_le_of_le_one_left (heatKernel_nonneg _ _) Clock.bump.le_one)
    exact ⟨by linarith only [lo,cmp],by linarith only [hi]⟩
  let f := fun ν : ↥(Local18.box M) =>
    (full K (powerIndex α γ) c ν.val).real (inside L ε)
  have low : BddBelow (range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨ν,rfl⟩
    exact measureReal_nonneg
  exact ⟨⨅ ν, f ν,h sub,fun ν hν => ciInf_le low (⟨ν,hν⟩ : ↥(Local18.box M))⟩

/-- Any fixed c in the original open interval works, including b=c in the final bound. -/
theorem interior_at {K : Law} {α γ c ρ : ℝ} (a : actualLaw.{v} K α γ)
    (wide : WideReturn K (powerIndex α γ) ρ) (hc : c ∈ Ioo (0:ℝ) (1/16)) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, (Local18.box (2*L)).Nonempty ∧
      ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ b ∈ Ioc (0:ℝ) c, ∀ μ ∈ Local18.box (2*L),
        C*b^ρ ≤ (full K (powerIndex α γ) b μ).real (inside L ε) := by
  let : ∀ t, IsMarkovKernel (K t) := SHEUnified.ZoomAccess.actual_markov a
  have sem := SHEUnified.ZoomAccess.scaleFromLaw a (actual_scaling a)
  let k := powerIndex α γ
  have hz0 := heatKernel_pos zero_lt_one 0
  refine ⟨max ((heatKernel 1 0)⁻¹+1) (heatKernel 128 0+1),fun L hL => ?_⟩
  obtain ⟨lz,ly⟩ := max_le_iff.mp hL
  have hl : 0 < L := lt_of_lt_of_le (by positivity) lz
  have hz : L⁻¹ < heatKernel 1 0 := by
    have t := (inv_lt_inv₀ hl (inv_pos.mpr hz0)).mpr (by linarith only [lz])
    rwa [inv_inv] at t
  have double : 0 < 2*L := by positivity
  have ne : (Local18.box (2*L)).Nonempty := by
    refine ⟨atom,?_⟩
    change (2*L)⁻¹ ≤ moment atom 1 ∧ moment atom 128 ≤ 2*L
    rw [atom_read,atom_read]
    exact ⟨((inv_le_inv₀ double hl).mpr (by linarith)).trans hz.le,by linarith⟩
  obtain ⟨M,d,hm,hd,hw⟩ := wide_each wide double ne
  let ε := (L-heatKernel 128 0)/4
  have he : 0 < ε := by unfold ε; linarith only [ly]
  obtain ⟨p,hp,ha⟩ := strict_access (ε:=ε) a hc hm hz (by unfold ε; linarith only [ly])
  have hcp := hc.1
  refine ⟨ne,ε,p*d/c^ρ,he,by positivity,fun b hb μ hμ => ?_⟩
  have hu : b/c ∈ Ioc (0:ℝ) 1 := ⟨div_pos hb.1 hcp,(div_le_one hcp).mpr hb.2⟩
  have eq : full K k c ∘ₖ full K k (b/c) = full K k b := by
    rw [sem _ hu c ⟨hcp,by linarith [hc.2]⟩,div_mul_cancel₀ _ hcp.ne']
  let : IsProbabilityMeasure (full K k (b/c) μ) := full_prob _ _ _ _
  let : ∀ ν, IsProbabilityMeasure (full K k c ν) := full_prob _ _ _
  let : IsProbabilityMeasure ((full K k c ∘ₖ full K k (b/c)) μ) := by
    rw [eq]
    exact full_prob _ _ _ _
  have hit := two_stage (P:=full K k (b/c)) (Q:=full K k c) μ
    (box_meas M) (inside_meas L ε) ha
  rw [eq] at hit
  calc
    _ = p*(d*(b/c)^ρ) := by rw [Real.div_rpow hb.1.le hcp.le]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hw _ hu μ hμ) hp.le).trans hit

theorem uniform_interior_zoom_return {K : Law} {α γ ρ : ℝ} (a : actualLaw.{v} K α γ)
    (wide : WideReturn K (powerIndex α γ) ρ) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ ε C bL : ℝ, 0 < ε ∧ 0 < C ∧ 0 < bL ∧
      ∀ b ∈ Ioc (0:ℝ) bL, C*b^ρ ≤ sInf ((fun μ =>
        (full K (powerIndex α γ) b μ).real (inside L ε)) '' Local18.box (2*L)) := by
  obtain ⟨L₀,h⟩ := interior_at a wide (c:=1/32) (by constructor <;> norm_num)
  refine ⟨L₀,fun L hL => ?_⟩
  obtain ⟨ne,ε,C,he,hc,hit⟩ := h L hL
  refine ⟨ε,C,1/32,he,hc,by norm_num,fun b hb => le_csInf (ne.image _) ?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  exact hit b hb μ hμ

end Unified.DotTakeover.Zoom
