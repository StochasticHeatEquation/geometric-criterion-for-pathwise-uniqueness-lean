import Actual.PullGrid
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Inclusion
open SheTheorem Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l} {p : Λ → Ω}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {δ : Index} {H : ℝ≥0 → Ω → ℝ → ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : Retains P F Q G p)
variable {W : WhiteNoise P F} {V : WhiteNoise Q G}
    (he : ∀ A, V.value A = W.value A ∘ p)

def liftGrid (r : GridRep P F) : (elementarySubspace P F).topologicalClosure :=
  Submodule.inclusion (elementarySubspace P F).le_topologicalClosure r.element

theorem approx_grid (x : (elementarySubspace P F).topologicalClosure) :
    ∃ r : ℕ → GridRep P F, Tendsto (fun n => liftGrid (r n)) atTop (𝓝 x) := by
  have step (n : ℕ) : ∃ r : GridRep P F, dist x (liftGrid r) < 1/((n:ℝ)+1) := by
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp
      (denseElementary (P:=P) (F:=F) x) (1/((n:ℝ)+1)) (by positivity)
    have he' : liftGrid (representative y) =
        Submodule.inclusion (elementarySubspace P F).le_topologicalClosure y :=
      Subtype.ext (representative_spec y)
    exact ⟨representative y,he'.symm ▸ hy⟩
  choose r hr using step
  exact ⟨r,tendsto_of_tendsto_of_dist tendsto_const_nhds (squeeze_zero
    (fun _ => dist_nonneg) (fun i => (hr i).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩

include h he

theorem Retains.walsh_closure {x : (elementarySubspace P F).topologicalClosure}
    {y : (elementarySubspace Q G).topologicalClosure}
    (hx : Lp.compMeasurePreserving _ h.product x.val = y.val) :
    Lp.compMeasurePreserving p h.law (closureIntegral W x) = closureIntegral V y := by
  obtain ⟨r,hr⟩ := approx_grid x
  have hi := Lp.isometry_compMeasurePreserving (p:=2) (E:=ℝ) h.product
  have hj := Lp.isometry_compMeasurePreserving (p:=2) (E:=ℝ) h.law
  have hs : Tendsto (fun n => liftGrid (h.grid (r n))) atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    rw [← hx]
    exact (hi.continuous.tendsto _).comp (tendsto_subtype_rng.mp hr)
  have hu := (hj.continuous.tendsto _).comp (((closureIntegral W).continuous.tendsto x).comp hr)
  refine tendsto_nhds_unique (hu.congr' ?_) (((closureIntegral V).continuous.tendsto y).comp hs)
  filter_upwards with n
  simp only [Function.comp_apply,liftGrid,closureIntegral_grid]
  exact h.gridValue he _

theorem Retains.walsh (hv : SheTheorem.PredictableField F H)
    (hi : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) :
    Lp.compMeasurePreserving p h.law (predictableIntegral W hv hi) =
      predictableIntegral V (h.realPred hv) (hi.comp_measurePreserving h.product) :=
  h.walsh_closure he rfl

theorem Retains.upTo (hv : SheTheorem.PredictableField F H)
    (hi : MemLp (zeroExtendField H) 2 (volume.prod (P.prod volume))) (t : ℝ≥0) :
    (integralUpTo V (h.realPred hv) (hi.comp_measurePreserving h.product) t : Λ → ℝ) =ᵐ[Q]
      (integralUpTo W hv hi t : Ω → ℝ) ∘ p := by
  have hW := Lp.coeFn_compMeasurePreserving (integralUpTo W hv hi t) h.law
  unfold integralUpTo at *
  rw [h.walsh he] at hW
  exact hW

end SHEClosed.Actual.Inclusion
