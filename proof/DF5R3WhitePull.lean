import DF5R3WhiteNoise

/-! Hilbert-space pullback for the scaled stochastic integral. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20.Window.White
set_option maxHeartbeats 1800000

open Shift.Transport
abbrev Cube (Ω : Type*) := ℝ × Ω × ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {h : ℝ≥0} (hh : 0 < h) (x : ℝ)

def reverseMap (h : ℝ≥0) (x : ℝ) : Cube Ω → Cube Ω :=
  Prod.map (fun r => r/(h:ℝ)) (Prod.map id (backSpace h x))

include hh in
theorem reverse_pres (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (reverseMap h x) (μ P) (ENNReal.ofReal (jac h) • μ P) := by
  have hp : 0 < (h:ℝ) := hh
  refine ⟨by unfold reverseMap backSpace; fun_prop,?_⟩
  rw [μ,reverseMap,← Measure.map_prod_map _ _ (by fun_prop) (by unfold backSpace; fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (meas_back x),Measure.map_id,
    div_map hp,space_map hh x,Measure.prod_smul_right,Measure.prod_smul_left,
    Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul hp.le]
  rfl

include hh in
theorem reverse_ae {p : Cube Ω → Prop} (hp : ∀ᵐ z ∂μ P, p z) :
    ∀ᵐ z ∂μ P, p (reverseMap h x z) :=
  (reverse_pres hh x P).quasiMeasurePreserving.ae (ae_iff.mpr (Measure.smul_absolutelyContinuous (ae_iff.mp hp)))

include hh in
theorem pre_mem (g : FieldL2 P) : MemLp ((g : Cube Ω → ℝ) ∘ reverseMap h x) 2 (μ P) :=
  ((Lp.memLp g).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (reverse_pres hh x P)

def pre (P : Measure Ω) [IsProbabilityMeasure P] : FieldL2 P →ₗ[ℝ] FieldL2 P where
  toFun g := (pre_mem hh x g).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(pre_mem hh x (f+g)).coeFn_toLp,
      Lp.coeFn_add ((pre_mem hh x f).toLp _) ((pre_mem hh x g).toLp _),
      (pre_mem hh x f).coeFn_toLp,(pre_mem hh x g).coeFn_toLp,
      reverse_ae hh x (Lp.coeFn_add f g)] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,Pi.add_apply,h₃,h₄,Function.comp_apply,h₅] <;> rfl
  map_smul' c f := by
    change (pre_mem hh x (c • f)).toLp _ = c • (pre_mem hh x f).toLp _
    apply Lp.ext
    filter_upwards [(pre_mem hh x (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((pre_mem hh x f).toLp _),(pre_mem hh x f).coeFn_toLp,
      reverse_ae hh x (Lp.coeFn_smul c f)] with z h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.smul_apply,h₃,Function.comp_apply,h₄] <;> rfl

def beforeGain (P : Measure Ω) [IsProbabilityMeasure P] : FieldL2 P →L[ℝ] FieldL2 P :=
  (pre hh x P).mkContinuous (ENNReal.ofReal (jac h) ^ (1 / (2:ℝ≥0∞)).toReal).toReal (by
    intro g
    have hm : AEStronglyMeasurable (g : Cube Ω → ℝ) (ENNReal.ofReal (jac h) • μ P) :=
      (Lp.aestronglyMeasurable g).smul_measure _
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae
      (show (pre hh x P g : Cube Ω → ℝ) =ᵐ[μ P] (g : Cube Ω → ℝ) ∘ reverseMap h x from
        (pre_mem hh x g).coeFn_toLp),
      eLpNorm_comp_measurePreserving hm (reverse_pres hh x P),
      eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ (Lp.aestronglyMeasurable g),
      smul_eq_mul,ENNReal.toReal_mul])

def pull (P : Measure Ω) [IsProbabilityMeasure P] : FieldL2 P →L[ℝ] FieldL2 P :=
  gain h • beforeGain hh x P

theorem pull_ae (g : FieldL2 P) :
    pull hh x P g =ᵐ[μ P] fun z => gain h * g (reverseMap h x z) := by
  refine (Lp.coeFn_smul (gain h) (beforeGain hh x P g)).trans ?_
  filter_upwards [(pre_mem hh x g).coeFn_toLp] with z hz
  exact congrArg (gain h * ·) hz

variable (W : WhiteNoise P F) (V : WhiteNoise P (speed F hh))

def agree : Submodule ℝ (FieldL2 P) where
  carrier := {z | ∃ (hx : z ∈ dom P (speed F hh)) (hy : pull hh x P z ∈ dom P F),
    closureIntegral V ⟨z,hx⟩ = closureIntegral W ⟨pull hh x P z,hy⟩}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, by simp, ?_⟩
    exact (map_zero (closureIntegral V)).trans ((map_zero (closureIntegral W)).symm.trans
      (congrArg (closureIntegral W) (Subtype.ext (map_zero (pull hh x P)).symm)))
  add_mem' := by
    rintro z y ⟨hx,hy,he⟩ ⟨hx',hy',he'⟩
    refine ⟨Submodule.add_mem _ hx hx',by rw [map_add];exact Submodule.add_mem _ hy hy',?_⟩
    have eq := congrArg₂ (· + ·) he he'
    rw [← map_add,← map_add] at eq
    exact eq.trans (congrArg (closureIntegral W) (Subtype.ext (map_add _ _ _).symm))
  smul_mem' := by
    rintro c z ⟨hx,hy,he⟩
    refine ⟨Submodule.smul_mem _ c hx,by rw [map_smul];exact Submodule.smul_mem _ c hy,?_⟩
    have eq := congrArg (c • ·) he
    rw [← map_smul,← map_smul] at eq
    exact eq.trans (congrArg (closureIntegral W) (Subtype.ext (map_smul _ _ _).symm))

theorem agree_closed : IsClosed (agree hh x W V : Set (FieldL2 P)) := by
  apply IsSeqClosed.isClosed
  intro u z hu ht
  choose hs hf he using hu
  have hp := ((pull hh x P).continuous.tendsto z).comp ht
  have hx := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
    (Eventually.of_forall hs)
  have hy := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hp
    (Eventually.of_forall hf)
  refine ⟨hx,hy,?_⟩
  have h₁ := ((closureIntegral V).continuous.tendsto ⟨z,hx⟩).comp
    (tendsto_subtype_rng.mpr (show Tendsto (fun n => (⟨u n,hs n⟩ : dom P (speed F hh)).val)
      atTop (𝓝 z) from ht))
  have h₂ := ((closureIntegral W).continuous.tendsto ⟨_,hy⟩).comp
    (tendsto_subtype_rng.mpr (show Tendsto (fun n => (⟨_,hf n⟩ : dom P F).val)
      atTop (𝓝 (pull hh x P z)) from hp))
  exact tendsto_nhds_unique (h₁.congr he) h₂


end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.reverse_pres
#print axioms Unified.Local20.Window.White.reverse_pres
#check @Unified.Local20.Window.White.reverse_ae
#print axioms Unified.Local20.Window.White.reverse_ae
#check @Unified.Local20.Window.White.pre_mem
#print axioms Unified.Local20.Window.White.pre_mem
#check @Unified.Local20.Window.White.pull_ae
#print axioms Unified.Local20.Window.White.pull_ae
#check @Unified.Local20.Window.White.agree_closed
#print axioms Unified.Local20.Window.White.agree_closed
