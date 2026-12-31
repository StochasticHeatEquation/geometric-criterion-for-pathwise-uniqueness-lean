import Unified.Theory09.MarkRate

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

open Laplace Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}

variable {L R n : ℕ}


def clockField (γ : ℝ) (u : Paths.Field Ω) (R : ℕ) (z : Ω × Point) :=
  markField γ u (test R) z.1 z.2

def signedRate (a : Index) (γ : ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (R : ℕ) (ω : Ω) (s : ℝ) :=
  markRate a (markField γ u (test R) ω) s - halfDrift X (test R) ω s

def clockValue (X : Paths.Process Ω) (R : ℕ) (ω : Ω) (s : ℝ) :=
  laplace R (X s.toNNReal ω)

def clockCost (a : Index) (γ : ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (R : ℕ) (ω : Ω) (s : ℝ≥0) :=
  (noiseDrift (stableRate a) γ (fun t => X t ω) u ω R s).toReal -
    heatCost (fun t => X t ω) R s

omit m in
theorem weighted_heat {ω : Ω} (hx : IsCadlag (fun s => X s ω)) (R : ℕ) (t : ℝ≥0) :
    IntegrableOn (fun r => clockValue X R ω r * halfDrift X (test R) ω r) (Ioc (0:ℝ) t) ∧
    clockPrimitive (fun r => clockValue X R ω r * halfDrift X (test R) ω r) t =
      heatCost (fun s => X s ω) R t := by
  have hf : Gaussian.IsTest (test R) := test_smooth R
  let Y := fun s => X s ω
  have he : (fun r => clockValue X R ω r * halfDrift X (test R) ω r) =ᵐ[heatWindow t]
      (fun s : ℝ => (1/2:ℝ) * laplace R (Function.leftLim Y s.toNNReal) *
        Gaussian.pair (Function.leftLim Y s.toNNReal) (deriv (deriv (test R)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (left_ae_pair hx hf),
      ae_restrict_of_ae (left_ae_pair hx (second_test hf))] with r hr h₁ h₂
    change Real.exp (-Gaussian.pair (Y r.toNNReal) (test R)) *
      (1/2 * Gaussian.pair (Y r.toNNReal) (deriv (deriv (test R)))) =
      1/2 * Real.exp (-Gaussian.pair (Function.leftLim Y r.toNNReal) (test R)) * _
    rw [h₁ hr.1,h₂ hr.1]
    ring
  exact ⟨(heat_integrable hx R t).integrable.congr he.symm,integral_congr_ae he⟩

theorem weighted_noise (S : LocalSolution D γ μ X u) (R : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      let b := markField γ u (test R) ω
      let g := fun s => clockValue X R ω s * markRate a b s
      IntegrableOn g (Ioc (0:ℝ) t) ∧
      clockPrimitive g t = (noiseDrift (stableRate a) γ (fun s => X s ω) u ω R t).toReal := by
  have hf : Gaussian.IsTest (test R) := test_smooth R
  filter_upwards [S.paths.cadlag,exp_noise S R,exp_removal S hf (test_nonneg R)]
    with ω hx he hi t
  intro b g
  let w := fun r => laplace R (Function.leftLim (fun s => X s ω) r)
  have h := rate_integral a b w t (hi t (intensity a) (by simp)).1
  have hg : g =ᵐ[heatWindow t] fun s : ℝ => w s.toNNReal * markRate a b s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (left_ae_pair hx hf)]
      with r hr h₁
    exact congrArg (fun y => Real.exp (-y) * markRate a b r) (h₁ hr.1)
  refine ⟨h.1.integrable.congr hg.symm,?_⟩
  rw [he t,ENNReal.toReal_ofReal]
  · exact (integral_congr_ae hg).trans h.2
  · exact integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (psi_nonneg _)

theorem rate_path (S : LocalSolution D γ μ X u) (R : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      let p := signedRate a γ X u R ω
      IntegrableOn p (Ioc (0:ℝ) t) ∧
      clockPrimitive p t = area a (clockField γ u R) t ω -
        (1/2:ℝ) * ∫ r in Ioc (0:ℝ) t, Gaussian.drift X (test R) ω r ∧
      IntegrableOn (fun r => clockValue X R ω r * p r) (Ioc (0:ℝ) t) ∧
      clockPrimitive (fun r => clockValue X R ω r * p r) t = clockCost a γ X u R ω t := by
  have hf : Gaussian.IsTest (test R) := test_smooth R
  obtain ⟨_,_,hi,he⟩ := S.equation _ hf
  filter_upwards [he,S.paths.cadlag,weighted_noise S R,ae_all_iff.mpr fun n : ℕ =>
    hi.localCost n] with ω hw hx hn hc t
  intro p
  obtain ⟨n,hnt⟩ := exists_nat_gt t
  have hb := (spent_mono a (clockField γ u R) ω hnt.le).trans_lt (hc n)
  obtain ⟨hr,hr'⟩ := plain_rate (a := a)
    (markField_measurable S.paths.predictable γ hf.1.continuous.measurable ω)
    (fun p => mark_pos γ u (test_nonneg R) (ω,p)) t hb
  have hd : IntegrableOn (halfDrift X (test R) ω) (Ioc (0:ℝ) t) :=
    (hw t).2.2.1.integrable.const_mul _
  obtain ⟨h₁,e₁⟩ := hn t
  obtain ⟨h₂,e₂⟩ := weighted_heat hx R t
  refine ⟨hr.integrable.sub hd.integrable,?_,?_,?_⟩
  · unfold clockPrimitive p signedRate
    rw [integral_sub hr hd]
    exact congrArg₂ (· - ·) hr' (integral_const_mul _ _)
  · simp only [p,signedRate,mul_sub]
    exact h₁.integrable.sub h₂.integrable
  · simp only [p,signedRate,mul_sub,clockPrimitive,clockCost]
    rw [integral_sub h₁ h₂]
    exact congrArg₂ (· - ·) e₁ e₂

end Unified.Theory09
