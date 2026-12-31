import FiniteRecord
import ReadCellFlow

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {μ : Measure ℝ} {X Y J : ℝ≥0 → Ω → sites n → ℝ} {T η : ℝ} {M : Model (sites n)}

structure LayerRead (W : WhiteNoise P F) (T : ℝ) (M : Model (sites n))
    (X : ℝ≥0 → Ω → sites n → ℝ) : Prop where
  ad : ∀ j, Adapted F (fun s ω => X s ω j)
  moment : ∀ j, MomentPath P T.toNNReal (fun s ω => X s ω j)
  pred : PredictableField F (cellField X)
  mem : MemLp (frame T (cellField X)) 2 (planeNoise P)
  actual : ∀ t : ℝ≥0, (t:ℝ) ≤ T → ∀ j, Recorded P (cellRecord W M t) (fun ω => X t ω j)

theorem layer_zero (W : WhiteNoise P F) (T : ℝ) (M : Model (sites n)) :
    LayerRead W T M 0 := by
  have h : cellField (0 : ℝ≥0 → Ω → sites n → ℝ) = 0 := by
    ext s ω x
    simp [cellField,stair,zeroOutside]
  refine ⟨fun _ _ => measurable_const,?_,?_,?_,fun _ _ _ =>
    ⟨fun _ => 0,measurable_const,ae_of_all _ fun _ => rfl⟩⟩
  · intro j
    exact ⟨fun _ => 0,continuousOn_const,fun _ _ => (Lp.coeFn_zero ..).symm⟩
  · rw [h]
    exact measurable_const
  · rw [h]
    exact (reads_L2 (reads_zero W)).ae_eq (ae_of_all _ fun z => by simp [frame_value])

theorem layer_source (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (p : LayerRead W T (whiteModel hn hξ hg hg') Y)
    (d : AllDriven W μ (burn T ξ γ (cellField Y)) X J)
    {t : ℝ≥0} (ht : (t:ℝ) ≤ T) (i j : sites n) :
    Recorded P (cellRecord W (whiteModel hn hξ hg hg') t)
      (sourceRead (fun s => J s.toNNReal) t i j) := by
  have hs : t ≤ T.toNNReal := by simpa using Real.toNNReal_mono ht
  have hm := back_moment (i := i) hξ hg hg' ((p.moment j).shorter hs)
  have r := driven_band hn hξ hg hg' d (burn_meas T ξ γ p.pred) ht i j
  refine recorded_limit (fun k => mesh_record W _ j le_rfl ?_ k)
    (mesh_converges hm (back_ad ξ γ (p.ad j)) r)
  intro s hs
  obtain ⟨f,mf,hf⟩ := p.actual s ((NNReal.coe_le_coe.mpr hs).trans ht) j
  let trim : WhiteRecord n t → WhiteRecord n s := fun z u v => z u ⟨v.val,v.property.trans hs⟩
  have mt : Measurable trim := by unfold trim; fun_prop
  have a : Recorded P (cellRecord W (whiteModel hn hξ hg hg') t) (fun ω => Y s ω j) :=
    ⟨f ∘ trim,mf.comp mt,hf⟩
  exact a.post (g := fun x => semigroup n (t-s) i j *
    (Real.sqrt 2 / (1/(n:ℝ)) * sigma0 ξ γ x)) (by unfold sigma0; fun_prop)

theorem recorded_state {t : ℝ≥0} {B : ℝ × Ω × ℝ → ℝ} (d : AllDriven W μ B X J)
    (mb : Measurable B) (i : sites n)
    (h : ∀ j, Recorded P (cellRecord W M t) (sourceRead (fun s => J s.toNNReal) t i j)) :
    Recorded P (cellRecord W M t) (fun ω => X t ω i) := by
  have hh := recorded_sum Finset.univ (fun j _ => h j)
  refine (hh.post (g := fun x => x + (semigroup n t *ᵥ seed n μ) i)
    (measurable_id.add measurable_const)).eq ?_
  filter_upwards [driven_sum d mb t i] with ω e
  exact sub_eq_iff_eq_add.mp e

variable [IsFiniteMeasure μ]

theorem layer_next (hn : 0 < n) (ht : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (p : LayerRead W T (whiteModel hn hξ hg hg') Y)
    (d : AllDriven W μ (burn T ξ γ (cellField Y)) X J) :
    LayerRead W T (whiteModel hn hξ hg hg') X := by
  have q := d.toDriven.predict hn
  have mb := burn_meas T ξ γ p.pred
  have cb := burn_confined T ξ γ (cellField Y)
  refine ⟨d.ad,driven_moment d mb _,q,?_,fun t h i => recorded_state d mb i
    (layer_source hn hξ hg hg' p d h i)⟩
  exact response_mem hn ht mb cb (burn_L2 hξ hg hg' p.mem)
    (window_pred T q).measurable_zeroExtend (frame_confined T (cellField X))
    (W := W) (μ := μ) (fun _ hp => d.grid hn mb cb hp)

theorem next_exists [F.IsRightContinuous] [F.IsComplete P] (μ : Measure ℝ)
    (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (p : LayerRead W T (whiteModel hn hξ hg hg') Y) :
    ∃ X J : ℝ≥0 → Ω → sites n → ℝ, AllDriven W μ (burn T ξ γ (cellField Y)) X J := by
  have fb := nonlinear_fb (T := T) P F hξ hg hg'
  obtain ⟨X,J,d⟩ := all_driven W μ n (fb.pred p.pred) (fb.mem p.pred p.mem)
  rw [nonlinear_eq] at d
  exact ⟨X,J,d⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.layer_zero
#print axioms Unified.Theory12.DC30.layer_zero
#check Unified.Theory12.DC30.layer_source
#print axioms Unified.Theory12.DC30.layer_source
#check Unified.Theory12.DC30.layer_next
#print axioms Unified.Theory12.DC30.layer_next
#check Unified.Theory12.DC30.next_exists
#print axioms Unified.Theory12.DC30.next_exists
