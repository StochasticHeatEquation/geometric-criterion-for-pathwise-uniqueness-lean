import L13Spatial

/- A density in L² in time and space produces ordered Bochner source
   increments on every mesh. All inequalities apply after zero extension.
   The density hypotheses are pathwise and impose no moment bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Spatial
open OrderChain.Rank (H)
open Unified.LinearInputs16.Unique
set_option maxHeartbeats 650000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

local instance : IsOrderedModule ℝ H where
  smul_le_smul_of_nonneg_left := by
    intro a ha b c h
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul a b,Lp.coeFn_smul a c,(Lp.coeFn_le _ _).mpr h] with y he he' hy
    rw [he,he',Pi.smul_apply,Pi.smul_apply]
    exact smul_le_smul_of_nonneg_left hy ha
  smul_le_smul_of_nonneg_right := by
    intro b hb a c h
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul a b,Lp.coeFn_smul c b,(Lp.coeFn_nonneg b).mpr hb] with y he he' hy
    rw [he,he',Pi.smul_apply,Pi.smul_apply]
    exact smul_le_smul_of_nonneg_right h hy

variable {A A' : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
  {Q' : Unified.LinearInputs16.Rows A'}

def domination (Q : Unified.LinearInputs16.Rows A) (Q' : Unified.LinearInputs16.Rows A') : Prop :=
  ∀ s t : ℝ≥0, s < t → ∀ x y, 0 ≤ Q.kernel (t,x) (s,y) ∧
    Q.kernel (t,x) (s,y) ≤ Q'.kernel (t,x) (s,y)

def source (hd : KernelDom Q) (s t : ℝ) (g : ℝ → H) : H :=
  ∫ r in Ioc s t, heat hd r.toNNReal t.toNNReal (g r)

lemma source_mem (hd : KernelDom Q) {s t : ℝ} {g : ℝ → H}
    (hg : Measurable g) (hm : MemLp g 2 (volume.restrict (Ioc s t))) :
    IntegrableOn (fun r : ℝ => heat hd r.toNNReal t.toNNReal (g r)) (Ioc s t) := by
  have hp := heat_meas hd t.toNNReal measurable_real_toNNReal hg
  exact (hm.integrable (by norm_num)).norm.mono' hp.aestronglyMeasurable
    (ae_of_all _ fun r => heat_contract hd r.toNNReal t.toNNReal (g r))

theorem source_order (hd : KernelDom Q) (hd' : KernelDom Q') (ho : domination Q Q')
    {s t : ℝ} {g f : ℝ → H} (hg : Measurable g) (hf : Measurable f)
    (hm : MemLp g 2 (volume.restrict (Ioc s t))) (hn : MemLp f 2 (volume.restrict (Ioc s t)))
    (hle : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ g r ∧ g r ≤ f r) :
    0 ≤ source hd s t g ∧ source hd s t g ≤ source hd' s t f := by
  have hh := hle.mono fun r hr => heat_order hd hd' r.toNNReal t.toNNReal
    (ho _ _) (g r) (f r) hr.1 hr.2
  exact ⟨integral_nonneg_of_ae (hh.mono fun _ h => h.1),
    integral_mono_ae (source_mem hd hg hm) (source_mem hd' hf hn) (hh.mono fun _ h => h.2)⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {W : SheTheorem.WhiteNoise P F} {R : Smooth.Frame} {q : Discrete.Mesh P}

def steps (hd : KernelDom Q) (q : Discrete.Mesh P) : Stability.HeatSteps :=
  fun n j => heat hd (q.time n j).toNNReal (q.time n (j+1)).toNNReal

def additions (hd : KernelDom Q) (q : Discrete.Mesh P) (g : Ω → ℝ → H) : Ω → Rank.Input :=
  fun ω n j => source hd (q.time n j) (q.time n (j+1)) (g ω)

def density (q : Discrete.Mesh P) (g : Ω → ℝ → H) : Prop :=
  ∀ᵐ ω ∂P, Measurable (g ω) ∧ MemLp (g ω) 2 (volume.restrict (Ioc 0 q.horizon))

theorem data_order (hd : KernelDom Q) (hd' : KernelDom Q') (ho : domination Q Q')
    {U V : Discrete.Evolution R W q} {g f : Ω → ℝ → H}
    (hg : density q g) (hf : density q f)
    (hstart : ∀ᵐ ω ∂P, 0 ≤ U.x ω ∧ U.x ω ≤ V.x ω)
    (hle : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 q.horizon), 0 ≤ g ω r ∧ g ω r ≤ f ω r)
    (hS : U.S = steps hd q) (hS' : V.S = steps hd' q)
    (ha : U.a = additions hd q g) (ha' : V.a = additions hd' q f) :
    Discrete.DataOrder U V := by
  refine ⟨hstart,?_,?_⟩
  · rw [ha,ha']
    unfold density at hg hf
    filter_upwards [hg,hf,hle] with ω hw hw' hx n j
    have hsub := Measure.restrict_mono_set (volume : Measure ℝ)
      (Ioc_subset_Ioc (q.grid.mem n j).1 (q.grid.mem n (j+1)).2)
    exact source_order hd hd' ho hw.1 hw'.1 (hw.2.mono_measure hsub) (hw'.2.mono_measure hsub)
      (ae_mono hsub hx)
  rw [hS,hS']
  exact fun n j => heat_order hd hd' _ _ (ho _ _)

end OrderChain.Spatial
#check OrderChain.Spatial.data_order
#print axioms OrderChain.Spatial.source_order
#print axioms OrderChain.Spatial.data_order
