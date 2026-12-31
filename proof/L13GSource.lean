import L13GDiscrete

/- A density in L² in time and space produces ordered Bochner source
   increments on every mesh. All inequalities apply after zero extension.
   The density hypotheses are pathwise and impose no moment bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.Spatial
open OrderChain.Spatial
open OrderChain.Rank (H)
open Unified.LinearInputs16.Unique
set_option maxHeartbeats 650000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {A A' : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
  {Q' : Unified.LinearInputs16.Rows A'}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {W : Driver P F R}  {q : Discrete.Mesh P}

def steps (hd : KernelDom Q) (q : Discrete.Mesh P) : Stability.HeatSteps :=
  fun n j => heat hd (q.time n j).toNNReal (q.time n (j+1)).toNNReal

def additions (hd : KernelDom Q) (q : Discrete.Mesh P) (g : Ω → ℝ → H) : Ω → OrderChain.Rank.Input :=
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

end AnyRank.Spatial
#check AnyRank.Spatial.data_order

#print axioms AnyRank.Spatial.data_order
