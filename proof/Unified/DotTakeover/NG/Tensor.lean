import Unified.DotTakeover.NG.Cylinder
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

def readThree (w v : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (ρ : FiniteMeasure ℝ) : Vec 3 :=
  ![Gaussian.pair ρ w, Gaussian.pair ρ v, squarePair K ρ]

def heatThree (w v : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (ρ : FiniteMeasure ℝ) : Vec 3 :=
  ![1/2 * Gaussian.pair ρ (deriv (deriv w)),
    1/2 * Gaussian.pair ρ (deriv (deriv v)), slotSum K ρ]

def directional (φ : Vec 3 → ℝ) (x v : Vec 3) := deriv (fun b : ℝ => φ (x + b • v)) 0

theorem directional_eq {d : ℕ} {φ : Vec d → ℝ} (h : ContDiff ℝ 2 φ) (x v : Vec d) :
    deriv (fun b : ℝ => φ (x+b • v)) 0 = fderiv ℝ φ x v := by
  simpa only [zero_smul,add_zero] using (along (h.differentiable (by decide)) x v 0).deriv

set_option maxHeartbeats 1600000 in
theorem three_cylinder {w v : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {φ : Vec 3 → ℝ}
    (hw : Test w) (hv : Test v) (hk : SmoothSum K) (h : ContDiff ℝ 2 φ) :
    Cylinder (fun ρ => φ (readThree w v K ρ))
      (fun ρ => directional φ (readThree w v K ρ) (heatThree w v K ρ)) := by
  obtain ⟨d,f,ψ,hf,hψ,he,hd⟩ := tensor_cylinder hk
  let g : Fin 2 → ℝ → ℝ := ![w,v]
  have hg (i) : Test (g i) := by fin_cases i; exact hw; exact hv
  let t := Fin.append g f
  let R := fun x : Vec (2+d) => fun i : Fin d => x (Fin.natAdd 2 i)
  let Z := fun x : Vec (2+d) => x (Fin.castAdd d (0:Fin 2))
  let L := fun x : Vec (2+d) => x (Fin.castAdd d (1:Fin 2))
  let W := fun x : Vec (2+d) => (![Z x,L x,ψ (R x)] : Vec 3)
  have hc : ContDiff ℝ 2 W := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ (fun _ => ℝ) (Fin.castAdd d (0:Fin 2)))
    · exact (contDiff_apply ℝ (fun _ => ℝ) (Fin.castAdd d (1:Fin 2)))
    · have hr : ContDiff ℝ 2 R := contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _
      exact hψ.comp hr
  have e (ρ) : W (origin ρ t) = readThree w v K ρ := by
    have er : R (origin ρ t) = origin ρ f := by
      funext i; simp [R,origin,t]
    simp only [W,Z,L,er,he,readThree]
    simp [origin,t,g]
  refine ⟨2+d,t,φ ∘ W,append_test hg hf,h.comp hc,fun ρ => congrArg φ (e ρ),?_⟩
  intro ρ
  have dh : HasDerivAt (fun s => W (heatLine ρ t s)) (heatThree w v K ρ) 0 := by
    have er (s) : R (heatLine ρ t s) = heatLine ρ f s := by
      funext i; simp [R,heatLine,origin,heatVector,t]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [W,Z,g,t,heatLine,heatVector,origin,heatThree] using
        scalar_line (Gaussian.pair ρ w) (1/2 * Gaussian.pair ρ (deriv (deriv w)))
    · simpa [W,L,g,t,heatLine,heatVector,origin,heatThree] using
        scalar_line (Gaussian.pair ρ v) (1/2 * Gaussian.pair ρ (deriv (deriv v)))
    · simp only [W,er]
      exact hd ρ
  have h' := (h.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0 dh
  have hz : heatLine ρ t 0 = origin ρ t := by simp [heatLine]
  dsimp only [Function.comp_def] at h'
  rw [hz,e] at h'
  simpa only [directional,directional_eq h,Function.comp_def] using h'

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

theorem Cylinder.ito {V D : FiniteMeasure ℝ → ℝ} (hv : Cylinder V D)
    (S : Gaussian.Solution W γ μ X u) (ha : 0 < a) (n : ℕ) (T t : ℝ≥0) :
    Formula P μ X u γ (shapeStop X u a (2*γ) n T t) t V D (rightSecond V) := by
  obtain ⟨d,f,φ,hf,hφ,he,hd⟩ := hv
  have hD : (fun ρ => fderiv ℝ φ (origin ρ f) (heatVector f ρ)) = D :=
    funext fun ρ => (directional_eq hφ _ _).symm.trans (hd ρ).deriv
  have h := atom_ito S ha n T t hf hφ
  dsimp only at h
  rw [hD,funext he] at h
  exact h

theorem tensor_stopped_ito (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    (n : ℕ) (T t : ℝ≥0) {w v : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {φ : Vec 3 → ℝ}
    (hw : Test w) (hv : Test v) (hk : SmoothSum K) (h : ContDiff ℝ 2 φ) :
    let V := fun ρ => φ (readThree w v K ρ)
    let D := fun ρ => directional φ (readThree w v K ρ) (heatThree w v K ρ)
    Formula P μ X u γ (shapeStop X u a (2*γ) n T t) t V D (rightSecond V) :=
  (three_cylinder hw hv hk h).ito S ha n T t

#print axioms tensor_stopped_ito
end Unified.NG
