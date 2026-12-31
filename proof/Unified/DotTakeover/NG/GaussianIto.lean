import Unified.DotTakeover.NG.Match
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

omit m in
theorem loss_eq {d : ℕ} {t : ℝ≥0} (M : Mesh 0 t) (φ : Vec d → ℝ)
    (Y N : ℝ≥0 → Ω → Vec d) (k : ℕ) (ω : Ω) :
    loss M φ Y N k ω = (φ (Y t ω) - φ (Y 0 ω)) -
      (linear M φ Y k ω + quadratic M φ Y N k ω) := by
  rw [← M.telescope (fun r => φ (Y r ω)) k]
  unfold loss totalError defect linear quadratic Mesh.total
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]

/- Nonlinear finite-dimensional Gaussian formula at the actual shape stop.
No auxiliary Itô hypothesis or bounded-derivative assumption is required. -/
set_option maxHeartbeats 1200000 in
theorem gaussian_stopped_ito {d : ℕ} (S : Gaussian.Solution W γ μ X u)
    (ha : 0 < a) (n : ℕ) (T t : ℝ≥0) (f : Fin d → ℝ → ℝ)
    (hf : ∀ i, Gaussian.IsTest (f i)) (φ : (Fin d → ℝ) → ℝ)
    (hφ : ContDiff ℝ 2 φ) :
    let σ := shapeStop X u a (2*γ) n T t
    let ν := stopped P σ
    let Y := fun ω => φ (fun i => Gaussian.pair (X (endTime σ t ω) ω) (f i))
    let R := fun p i => Gaussian.pair (preState X p) (f i)
    let A := fun p i => (1/2:ℝ) * Gaussian.pair (preState X p) (deriv (deriv (f i)))
    let J := fun y i => f i y
    let H := fun p => fderiv ℝ φ (R p) (A p)
    let Q := fun p : (Ω × ℝ) × ℝ =>
      fderiv ℝ (fderiv ℝ φ) (R p.1) (J p.2) (J p.2) * rate u (2*γ) p
    Integrable Y P ∧ Integrable H ν ∧ Integrable Q (ν.prod volume) ∧
    (∫ ω, Y ω ∂P) - φ (fun i => Gaussian.pair μ (f i)) =
      (∫ p, H p ∂ν) + ∫ p, Q p ∂ν.prod volume := by
  intro σ ν Y R A J H Q
  let M := mesh (show (0:ℝ≥0) ≤ t from bot_le)
  let Z := proj X σ f
  let N := mart μ X σ f
  let U := fun r ω => φ (Z r ω)
  have hi : ∀ r, Integrable (U r) P := (weight_data S ha n T t hf hφ.continuous).2.2
  have hi' : Y = U t := by
    funext ω
    unfold Y U Z proj readAt
    rw [Real.toNNReal_coe]
  have hz : (∫ ω, U 0 ω ∂P) = φ (origin μ f) := by
    have he := (proj_zero S.paths σ f).mono fun ω hw => congrArg φ hw
    calc
      _ = (∫ _ω, φ (origin μ f) ∂P) := integral_congr_ae he
      _ = _ := by simp
  have hl : Matched P ν (linear M φ Z) H := match_linear S ha n T t M hf hφ
  have hq : Matched P (ν.prod volume) (quadratic M φ Z N) Q := match_quadratic S ha n T t M hf hφ
  refine ⟨by rw [hi']; exact hi t,hl.right,hq.right,?_⟩
  obtain ⟨B,hB,hp⟩ := projection_data S ha n T t hf
  choose C hc using fun i => bounded S ha n T t (hf i)
  let q := fun i => bracket u γ σ (f i)
  have hn (i) : Bounded (coord N i) (q i) F P (C i) := hc i
  have he (k) : Mean P (loss M φ Z N k)
      (((∫ ω, U t ω ∂P) - ∫ ω, U 0 ω ∂P) -
      ((∫ ω, linear M φ Z k ω ∂P) + ∫ ω, quadratic M φ Z N k ω ∂P)) := by
    have hu (r) : Mean P (U r) (∫ ω, U r ω ∂P) := ⟨hi r,rfl⟩
    have ha' : Mean P (linear M φ Z k) (∫ ω, linear M φ Z k ω ∂P) := ⟨hl.left k,rfl⟩
    have hb' : Mean P (quadratic M φ Z N k) (∫ ω, quadratic M φ Z N k ω ∂P) := ⟨hq.left k,rfl⟩
    exact (((hu t).sub (hu 0)).sub (ha'.add hb')).congr
      (Eventually.of_forall fun ω => (loss_eq M φ Z N k ω).symm) rfl
  have hd := loss_limit M hφ hB hp hn (fun k => (he k).1)
  have hl' := (hl.lim.add hq.lim).add hd
  rw [add_zero] at hl'
  have he' := tendsto_nhds_unique hl' ((tendsto_const_nhds
    (x := (∫ ω, U t ω ∂P) - ∫ ω, U 0 ω ∂P)).congr fun k => by
      rw [(he k).2]
      ring)
  rw [hi']
  rw [hz] at he'
  exact he'.symm

#print axioms gaussian_stopped_ito
end Unified.NG
