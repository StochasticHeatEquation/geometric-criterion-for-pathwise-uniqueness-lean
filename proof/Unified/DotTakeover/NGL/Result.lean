import Unified.DotTakeover.NGL.Heat
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.NGL
open Theory09
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

variable {x₀ β c h k x : ℝ} {p : Polynomial ℝ} {i : Fin 4}
    {K U : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ} {ρ : FiniteMeasure ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {n : ℕ} {T t : ℝ≥0} [F.IsRightContinuous] [F.IsComplete P]

def coeff (u : Paths.Field Ω) (B : ℝ → ℝ) (h k x : ℝ) (p : Ω × ℝ) :=
  let z := weightedMass u (weight h k x) p
  B z / z

def slotTerm (X : Paths.Process Ω) (u : Paths.Field Ω) (B : ℝ → ℝ) (h k x : ℝ)
    (K : ℝ → ℝ → ℝ) (p : Ω × ℝ) :=
  coeff u B h k x p * NG.slotSum (weightedKernel h k x K) (preState X p)

def Result (P : Measure Ω) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (γ : ℝ) (σ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (B : ℝ → ℝ) (i : Fin 4)
    (c h k x : ℝ) (K : ℝ → ℝ → ℝ) (s : ℝ) :=
  let ν := stopped P σ
  let V := NG.shapeValue B i c h k x K
  let Y := fun ω => V (X (endTime σ t ω) ω)
  let D := fun p => baseHeat B i c h k x K (preState X p)
  let J := fun p : (Ω × ℝ) × ℝ => NG.rightSecond V (preState X p.1) p.2 * rate u (2*γ) p
  Integrable Y P ∧ Integrable D ν ∧ Integrable J (ν.prod volume) ∧
    (∫ ω, Y ω ∂P) - V μ = ((∫ p, D p ∂ν) + flag i * s) + ∫ p, J p ∂ν.prod volume

theorem finite_result (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (_hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (hk : SmoothSum K) (i : Fin 4)
    (hi : Integrable (slotTerm X u (Bsharp x₀ β p) h k x K)
      (stopped P (shapeStop X u a (2*γ) n T t))) :
    let σ := shapeStop X u a (2*γ) n T t
    let B := Bsharp x₀ β p
    Result P μ X u γ σ t B i c h k x K (∫ v, slotTerm X u B h k x K v ∂stopped P σ) := by
  intro σ B
  let D := fun v => baseHeat B i c h k x K (preState X v)
  let H := fun v => NG.shapeHeat B i c h k x K (preState X v)
  let J := slotTerm X u B h k x K
  obtain ⟨hy,hd,hq,he⟩ := NG.certificate_four S ha hn T t hh c k x hx hβ p hk i
  obtain ⟨d,hδ,hl⟩ := NG.weight_floor ha hh x k hn
  have heq : H =ᵐ[stopped P σ] fun v => D v + flag i * J v := by
    filter_upwards [stopped_state S.paths ha (2*γ) n T t,stopped_left S.paths σ] with v hv hr
    have hz := hδ.trans_le (hl _ hv.2)
    unfold H D J slotTerm coeff
    rw [hr]
    exact actual_heat_eq hx hβ p c K hz i
  have hJ : Integrable (fun v => flag i * J v) (stopped P σ) := hi.const_mul _
  have hD : Integrable D (stopped P σ) := by
    apply (hd.sub hJ).congr
    filter_upwards [heq] with v hv
    exact sub_eq_iff_eq_add.mpr hv
  refine ⟨hy,hD,hq,he.trans (congrArg (fun x => x + _) ?_)⟩
  exact (integral_congr_ae heq).trans ((integral_add hD hJ).trans
    (congrArg (_ + ·) (integral_const_mul _ _)))

set_option maxHeartbeats 1400000 in
theorem result_limit (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (hn : 0 < n) (T t : ℝ≥0) (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (i : Fin 4) (ht : Approx R K)
    {q : ℕ → ℝ} {s : ℝ} (hlim : Tendsto q atTop (𝓝 s))
    (hr : ∀ j, Result P μ X u γ (shapeStop X u a (2*γ) n T t) t (Bsharp x₀ β p)
      i c h k x (R j) (q j)) :
    Result P μ X u γ (shapeStop X u a (2*γ) n T t) t (Bsharp x₀ β p) i c h k x K s := by
  let σ := shapeStop X u a (2*γ) n T t
  let ν := stopped P σ
  let B := Bsharp x₀ β p
  let V := fun U => NG.shapeValue B i c h k x U
  let E := fun ω => X (endTime σ t ω) ω
  let D := fun U v => baseHeat B i c h k x U (preState X v)
  let J := fun U (v : (Ω × ℝ) × ℝ) =>
    NG.rightSecond (V U) (preState X v.1) v.2 * rate u (2*γ) v
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have : IsFiniteMeasure ν := stopped_finite hσ (t := t) (fun _ => min_le_left ..)
  have hh' := ha.trans_le hh
  obtain ⟨d,hd,hl⟩ := NG.weight_floor ha hh x k hn
  have hstate := stopped_state S.paths ha (2*γ) n T t
  obtain ⟨A,hA,hv⟩ := value_bound hx hβ p hc hh' k x
  have hy := strong_dct (P := P) (U := fun j ω => V (R j) (E ω)) (V := fun ω => V K (E ω))
    (fun j => (hr j).1) (integrable_const (A * (μ.mass + n:ℝ)))
    ((NG.terminal_mass S.paths a (2*γ) n T t).mono fun ω hω j =>
      (hv _ (ht.good j) _ i).trans (mul_le_mul_of_nonneg_left hω hA))
    (Eventually.of_forall fun ω => ht.v hh' c k x B i (E ω))
  obtain ⟨M,hm⟩ := heat_bound hx hβ p hc hh' k x n hd i
  have hD := strong_dct (P := ν) (U := fun j => D (R j)) (V := D K)
    (fun j => (hr j).2.1) (integrable_const M) (hstate.mono fun v h j =>
      hm _ (ht.good j) _ h.1 (hl _ h.2)) (Eventually.of_forall fun v =>
        ht.heat hh' c k x B i (preState X v))
  obtain ⟨C,_,hj⟩ := second_bound hx hβ p hc hh' k x hd
  have hstate' : ∀ᵐ v ∂ν.prod (volume : Measure ℝ), d ≤ Z h k x (preState X v.1) :=
    Measure.quasiMeasurePreserving_fst.ae (hstate.mono fun v h => hl _ h.2)
  have hJ := strong_dct (P := ν.prod volume) (U := fun j => J (R j)) (V := J K)
    (fun j => (hr j).2.2.1) ((shape_clock S.paths ha (2*γ) n T t).norm.const_mul C)
    (hstate'.mono fun v h j => (norm_mul ..).le.trans
      (mul_le_mul_of_nonneg_right (hj _ (ht.good j) _ h v.2 i) (norm_nonneg _)))
    (hstate'.mono fun v h => (ht.noise hx hβ p hc hh' (hd.trans_le h) v.2 i).mul_const _)
  exact ⟨hy.1,hD.1,hJ.1,tendsto_nhds_unique (hy.2.sub (ht.v hh' c k x B i μ))
    (((hD.2.add (hlim.const_mul (flag i))).add hJ.2).congr fun j => (hr j).2.2.2.symm)⟩

end Unified.NGL
