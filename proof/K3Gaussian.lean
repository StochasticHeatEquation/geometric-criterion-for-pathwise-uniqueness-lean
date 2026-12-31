import Unified.MildWhiteShift
import Unified.Theory05.NoiseControl
import Unified.Theory05.WalshApplication
import Unified.Theory05.HilbertWindow

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Theory05.Walsh Theory05.Levy
open scoped NNReal ENNReal
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P]

theorem history_bound {Z Y : ℝ≥0 → Ω → ℝ} (h : PairLocal Z Y F P)
    (hy : Y 0 = fun _ => 1) (hp : ∀ t ω, 0 ≤ Y t ω)
    (t : ℝ≥0) {A : Set Ω} (ha : MeasurableSet[F 0] A) :
    Integrable (Y t) P ∧ (∫ ω in A, Y t ω ∂P) ≤ P.real A := by
  obtain ⟨τ,hτ,hm⟩ := h
  let V (n : ℕ) := stoppedProcess Y (τ n) t
  have hv (n) : Integrable (V n) P := (hm n).2.integrable t
  have hn (n ω) : 0 ≤ V n ω := hp _ _
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (Y t ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n h
    exact (stoppedProcess_eq_of_le h.le).symm
  have hi := (integrable_limit hv hn (fun n => stopped_mass (hm n).2 hy t) hl).1
  refine ⟨hi,le_of_tendsto' (clip_limit hv hn hi (hp t) hl (le_refl (0:ℝ)) A) ?_⟩
  intro n
  refine le_trans (integral_mono ((hv n).inf (hi.add (integrable_const 0))).integrableOn
    (hv n).integrableOn (fun _ => min_le_left ..)) ?_
  have hz : stoppedProcess Y (τ n) 0 = fun _ => 1 := by
    funext ω
    rw [stoppedProcess_eq_of_le (show ((0:ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω from bot_le),hy]
  have he := (hm n).2.setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le) ha
  simpa [V,hz] using he.symm.le

def control (f : ℝ → ℝ) (δ : ℝ≥0) : Theory05.Walsh.Field Ω :=
  kernel (-f) (fun _ _ _ => 0) 1 1 δ

theorem sign (f : ℝ → ℝ) {δ s : ℝ≥0} (hs : s ∈ Ioc 0 δ) (ω : Ω) (y : ℝ) :
    Real.sqrt 2 * control f δ s ω y = -(f y / (δ:ℝ)) := by
  have hd : (0:ℝ) < δ := NNReal.coe_pos.mpr (hs.1.trans_le hs.2)
  simp [control,kernel,timeWindow,hs]
  <;> field_simp

variable [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

theorem gaussian_law {f : ℝ → ℝ} (hf : Continuous f) (sf : HasCompactSupport f)
    (δ : ℝ≥0) :
    ∃ L : Ω → ℝ, (∀ ω, 0 < L ω) ∧ Measurable[F δ] L ∧
      (∀ A : Set Ω, MeasurableSet[F 0] A →
        (∫ ω in A, L ω ∂P) = P.real A ∧
        (∫ ω in A, L ω ^ 2 ∂P) ≤ Real.exp (budget (-f) 1 1 δ) * P.real A) ∧
      (let Q := law P L
       ∃ _hq : IsProbabilityMeasure Q, Q ≪ P ∧ P ≪ Q ∧ F.IsComplete Q ∧
          ∃ V : WhiteNoise Q F, V.value = Noise.value W (control f δ)) := by
  let u : Paths.Field Ω := fun _ _ _ => 0
  have hu : Paths.PredictableField F.predictable u := by
    unfold Paths.PredictableField u
    exact measurable_const
  have ha : Continuous (-f) := hf.neg
  have hs : HasCompactSupport (-f) := sf.neg
  let pk := kernel_pred ha.measurable hu 1 1 δ
  let lk := kernel_local P ha hs u (le_refl (1:ℝ)) 1 δ
  let Z := likelihood W pk lk
  have hj := joint_of_scalar W pk lk (scalar W) (d := 0) Fin.elim0
  have hl := Joint.exponentials W pk lk hj regular Grid.real_ito δ
  have hb := bound ha hs u (le_refl (1:ℝ)) 1 δ
  obtain ⟨hm,h₂⟩ := true_density W pk lk δ hb hl
  refine ⟨Z δ,positive W pk lk δ,?_,?_,?_⟩
  · simpa only [cap,min_self,Z] using (hm.1 δ).measurable
  · intro A hA
    constructor
    · have he := hm.setIntegral_eq (show (0:ℝ≥0) ≤ δ from bot_le) hA
      simpa [cap,Z,initial] using he.symm
    · have hzero : cap (doubled W pk lk) δ 0 = fun _ => 1 := by
        funext ω
        simp [cap,doubled,(localIntegral_spec W pk lk).2.1,energy,pathEnergy]
      obtain ⟨iy,hy⟩ := history_bound hl hzero (fun _ _ => (Real.exp_pos _).le) δ hA
      have iz : Integrable (fun ω => Z δ ω ^ 2) P := by
        simpa only [cap,min_self,Z] using (h₂ δ).1
      let C := Real.exp (budget (-f) 1 1 δ)
      refine le_trans (integral_mono iz.integrableOn (iy.const_mul C).integrableOn ?_) ?_
      · intro ω
        change likelihood W pk lk δ ω ^ 2 ≤ C * doubled W pk lk (min δ δ) ω
        rw [min_self,square_identity]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb δ le_rfl ω))
          (Real.exp_pos _).le
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le
  · obtain ⟨p,hq,hp,hc,V,hv,_⟩ := Noise.short_white W (scalar W) regular ha hs hu
        (le_refl (1:ℝ)) 1 δ
    exact ⟨p,hq,hp,hc,V,hv⟩

theorem restart {f : ℝ → ℝ} (hf : Continuous f) (sf : HasCompactSupport f)
    (b δ : ℝ≥0) :
    let G := Unified.Shift.filtration (τ := fun _ => b) (isStoppingTime_const F b)
    ∃ L : Ω → ℝ, (∀ ω, 0 < L ω) ∧ Measurable[F (b+δ)] L ∧
      (∀ A : Set Ω, MeasurableSet[F b] A →
        (∫ ω in A, L ω ∂P) = P.real A ∧
        (∫ ω in A, L ω ^ 2 ∂P) ≤ Real.exp (budget (-f) 1 1 δ) * P.real A) ∧
      (let Q := law P L
       ∃ _hq : IsProbabilityMeasure Q, Q ≪ P ∧ P ≪ Q ∧ G.IsComplete Q ∧
          ∃ V : WhiteNoise Q G,
            V.value = Noise.value (Unified.Shift.white W b) (control f δ)) := by
  intro G
  obtain ⟨L,hL,hm,hA,hq⟩ := gaussian_law (Unified.Shift.white W b) hf sf δ
  refine ⟨L,hL,?_,fun A ha => hA A ?_,hq⟩
  · rwa [← Unified.Shift.const F b δ]
  · rwa [Unified.Shift.const,add_zero]

#print axioms restart
#print axioms history_bound
#print axioms sign
#print axioms gaussian_law
end SHEUnified.K3.White