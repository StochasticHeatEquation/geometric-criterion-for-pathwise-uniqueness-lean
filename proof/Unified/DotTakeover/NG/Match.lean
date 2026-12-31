import Unified.DotTakeover.NG.Projection
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {d : ℕ} {f : Fin d → ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

def e (i : Fin d) : Vec d := Pi.single i 1

theorem expand (L : Vec d →L[ℝ] ℝ) (v : Vec d) :
    (∑ i, L (e i) * v i) = L v := by
  have he : ∑ i, v i • e i = v := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem expand₂ (Q : Vec d →L[ℝ] Vec d →L[ℝ] ℝ) (v : Vec d) :
    (∑ i, ∑ j, Q (e i) (e j) * (v i * v j)) = Q v v := by
  have hh (i) : (∑ j, Q (e i) (e j) * (v i * v j)) = v i * Q (e i) v := by
    conv_rhs => rw [← expand (Q (e i)) v,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hh]
  have he : ∑ i, v i • e i = v := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  have eq : (∑ i, v i • Q (e i)) = Q v := by
    exact (show ∑ i, v i • Q (e i) = Q (∑ i, v i • e i) by simp [map_sum]).trans
      (congrArg Q he)
  exact (show (∑ i, v i * Q (e i) v) = (∑ i, v i • Q (e i)) v by
    simp).trans (congrArg (fun L : Vec d →L[ℝ] ℝ => L v) eq)

variable {t : ℝ≥0}

def linear (M : Mesh 0 t) (φ : Vec d → ℝ) (Y : ℝ≥0 → Ω → Vec d) (k : ℕ) (ω : Ω) :=
  M.total (fun l r => fderiv ℝ φ (Y l ω) (Y r ω - Y l ω)) k

def quadratic (M : Mesh 0 t) (φ : Vec d → ℝ) (Y N : ℝ≥0 → Ω → Vec d) (k : ℕ) (ω : Ω) :=
  M.total (fun l r =>
    fderiv ℝ (fderiv ℝ φ) (Y l ω) (N r ω - N l ω) (N r ω - N l ω) / 2) k

def driftTerm (X : Paths.Process Ω) (f : Fin d → ℝ → ℝ) (φ : Vec d → ℝ) (p : Ω × ℝ) :=
  fderiv ℝ φ (physical X f p) (fun i => heatDrift X (f i) p)

def noiseTerm (X : Paths.Process Ω) (u : Paths.Field Ω) (γ : ℝ)
    (f : Fin d → ℝ → ℝ) (φ : Vec d → ℝ) (p : (Ω × ℝ) × ℝ) :=
  fderiv ℝ (fderiv ℝ φ) (physical X f p.1) (fun i => f i p.2) (fun i => f i p.2) *
    rate u (2*γ) p

theorem match_linear (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (M : Mesh 0 t) (hf : ∀ i, Gaussian.IsTest (f i))
    {φ : Vec d → ℝ} (h : ContDiff ℝ 2 φ) :
    let σ := shapeStop X u a (2*γ) n T t
    Matched P (stopped P σ) (linear M φ (proj X σ f)) (driftTerm X f φ) := by
  intro σ
  let Y := proj X σ f
  let G := fun (i : Fin d) x => fderiv ℝ φ x (e i)
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  have hm (i : Fin d) : Matched P (stopped P σ)
      (fun k ω => M.total (fun l r => G i (Y l ω) * (Y r ω i - Y l ω i)) k)
      (fun p => G i (physical X f p) * heatDrift X (f i) p) := by
    have hg : Continuous (G i) := (first_cont h).continuous.clm_apply continuous_const
    obtain ⟨hm,⟨D,hb⟩,_⟩ := weight_data S ha n T t hf hg
    refine match_cells M (fst_stop hσ) clock_meas (stopped_time hσ ht)
      (Δ := fun l r ω => Y r ω i - Y l ω i)
      (heat_integrable S ha n T t (hf i)) hm hb ?_ ?_
    · filter_upwards [proj_pre S.paths hσ f] with p hp using congrArg (G i) hp
    · exact fun l r hlr => read_step S ha n T t (hf i) hlr (hm l) (hb.mono fun _ h => h.2 l)
  apply (Matched.sum hm).congr
  · intro k ω
    unfold Mesh.total linear
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      expand (fderiv ℝ φ (Y (M.p k j) ω)) (Y (M.p k (j+1)) ω - Y (M.p k j) ω)
  · exact fun p => expand _ (fun i => heatDrift X (f i) p)

set_option maxHeartbeats 1200000 in
theorem match_quadratic (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) (M : Mesh 0 t) (hf : ∀ i, Gaussian.IsTest (f i))
    {φ : Vec d → ℝ} (h : ContDiff ℝ 2 φ) :
    let σ := shapeStop X u a (2*γ) n T t
    Matched P ((stopped P σ).prod volume) (quadratic M φ (proj X σ f) (mart μ X σ f))
      (noiseTerm X u γ f φ) := by
  intro σ
  let Y := proj X σ f
  let N := mart μ X σ f
  let G := fun (i j : Fin d) x => fderiv ℝ (fderiv ℝ φ) x (e i) (e j)
  let v := fun l r ω => N r ω - N l ω
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  have ht : ∀ ω, σ ω ≤ t := fun _ => min_le_left ..
  have hm (i j : Fin d) : Matched P ((stopped P σ).prod volume)
      (fun k ω => M.total (fun l r => G i j (Y l ω) * (v l r ω i * v l r ω j / 2)) k)
      (fun p => G i j (physical X f p.1) * cov u γ (f i) (f j) p) := by
    have hg : Continuous (G i j) :=
      ((second_cont h).clm_apply continuous_const).clm_apply continuous_const
    obtain ⟨hm,⟨D,hb⟩,_⟩ := weight_data S ha n T t hf hg
    refine match_cells M ((fst_stop hσ).comp Measure.quasiMeasurePreserving_fst)
      (clock_meas.comp measurable_fst)
      (Measure.quasiMeasurePreserving_fst.ae (stopped_time hσ ht))
      (Δ := fun l r ω => v l r ω i * v l r ω j / 2)
      (cov_integrable S ha n T t (hf i) (hf j)) hm hb ?_ ?_
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (proj_pre S.paths hσ f)]
        with p hp using congrArg (G i j) hp
    · exact fun l r hlr => cov_step S ha n T t (hf i) (hf j) hlr (hm l) (hb.mono fun _ h => h.2 l)
  apply (Matched.sum (fun i => Matched.sum (hm i))).congr
  · intro k ω
    unfold quadratic Mesh.total
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d))) (t := Finset.range (k+1))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← expand₂]
    simp_rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => (mul_div_assoc ..).symm
  · intro p
    unfold noiseTerm
    rw [← expand₂]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (mul_assoc ..).symm

end Unified.NG
