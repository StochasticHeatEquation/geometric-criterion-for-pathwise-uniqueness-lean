import K3Fixed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Theory05.Walsh Theory05.Levy
open scoped NNReal ENNReal
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P]


variable [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

theorem gaussian_square_law {f : ℝ → ℝ} (hf : Continuous f) (sf : HasCompactSupport f)
    (δ : ℝ≥0) :
    ∃ L : Ω → ℝ, (∀ ω, 0 < L ω) ∧ Measurable[F δ] L ∧
      (∀ A : Set Ω, MeasurableSet[F 0] A →
        (∫ ω in A, L ω ∂P) = P.real A ∧
        (∫ ω in A, L ω ^ 2 ∂P) ≤ Real.exp (budget (-f) 1 1 δ) * P.real A) ∧
      Integrable (fun w => L w ^ 2) P ∧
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
  have hj := joint_of_scalar W pk lk (Theory05.Walsh.scalar W) (d := 0) Fin.elim0
  have hl := Joint.exponentials W pk lk hj regular Grid.real_ito δ
  have hb := bound ha hs u (le_refl (1:ℝ)) 1 δ
  obtain ⟨hm,h₂⟩ := true_density W pk lk δ hb hl
  refine ⟨Z δ,positive W pk lk δ,?_,?_,?_,?_⟩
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
  · simpa only [cap,min_self,Z] using (h₂ δ).1
  · obtain ⟨p,hq,hp,hc,V,hv,_⟩ := Noise.short_white W (Theory05.Walsh.scalar W) regular ha hs hu
        (le_refl (1:ℝ)) 1 δ
    exact ⟨p,hq,hp,hc,V,hv⟩

theorem restart_sq {f : ℝ → ℝ} (hf : Continuous f) (sf : HasCompactSupport f)
    (b δ : ℝ≥0) :
    let G := Unified.Shift.filtration (τ := fun _ => b) (isStoppingTime_const F b)
    ∃ L : Ω → ℝ, (∀ ω, 0 < L ω) ∧ Measurable[F (b+δ)] L ∧
      (∀ A : Set Ω, MeasurableSet[F b] A →
        (∫ ω in A, L ω ∂P) = P.real A ∧
        (∫ ω in A, L ω ^ 2 ∂P) ≤ Real.exp (budget (-f) 1 1 δ) * P.real A) ∧
      Integrable (fun w => L w ^ 2) P ∧
      (let Q := law P L
       ∃ _hq : IsProbabilityMeasure Q, Q ≪ P ∧ P ≪ Q ∧ G.IsComplete Q ∧
          ∃ V : WhiteNoise Q G,
            V.value = Noise.value (Unified.Shift.white W b) (control f δ)) := by
  intro G
  obtain ⟨L,hL,hm,hA,hq⟩ := gaussian_square_law (Unified.Shift.white W b) hf sf δ
  refine ⟨L,hL,?_,fun A ha => hA A ?_,hq⟩
  · rwa [← Unified.Shift.const F b δ]
  · rwa [Unified.Shift.const,add_zero]


#print axioms restart_sq
end SHEUnified.K3.White
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP
open Group13.Band Unified.Local17.Physical
open scoped NNReal ENNReal Unified.Conv
noncomputable section
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing

namespace SHEUnified.K3.Zoom
open White Cut Unified.Theory10 CriticalGeometry Unified.Theory06.Vague
variable {γ ε M : ℝ} {f : AbsorptionSign.Test} {A : Set (ℝ → ℝ)}


open Theory05.Walsh Theory05.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
def squareW (W : WhiteNoise P F) (sf : HasCompactSupport (⇑f)) (r δ : ℝ≥0) : Ω → ℝ :=
  Classical.choose (White.restart_sq W f.continuous sf r δ)
theorem squareW_spec (W : WhiteNoise P F) (sf : HasCompactSupport (⇑f)) (r δ : ℝ≥0) :
    let l := squareW W sf r δ
    (∀ w, 0 < l w) ∧ Measurable[F (r+δ)] l ∧ Integrable (fun w => l w ^ 2) P ∧
      ∀ E : Set Ω, MeasurableSet[F r] E →
        (∫ w in E, l w ∂P) = P.real E ∧
        (∫ w in E, l w ^ 2 ∂P) ≤ Real.exp (budget (-⇑f) 1 1 δ) * P.real E := by
  obtain ⟨a,b,c,d,_⟩ := Classical.choose_spec (White.restart_sq W f.continuous sf r δ)
  exact ⟨a,b,d,c⟩

#print axioms squareW_spec
end SHEUnified.K3.Zoom