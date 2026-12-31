import Unified.Local16.CausalJoint14
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory Filter Set Topology TopologicalSpace SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal Unified.Conv RealInnerProductSpace Classical
noncomputable section
namespace SHEG14.Restrict.Slab

abbrev region (T : ℝ≥0) := (volume : Measure Plane).restrict (strip T)
abbrev State (T : ℝ≥0) := Lp ℝ 2 (region T)

theorem measurable_strip (T : ℝ≥0) : MeasurableSet (strip T) :=
  measurableSet_Ioo.prod MeasurableSet.univ

variable {T : ℝ≥0}

theorem on_strip {p : Plane → Prop} (h : ∀ᵐ z ∂region T, p z) :
    ∀ᵐ z : Plane ∂volume, z ∈ strip T → p z :=
  (ae_restrict_iff' (measurable_strip T)).mp h

theorem outside_zero_mem (u : State T) :
    MemLp ((strip T).indicator ⇑u) 2 volume :=
  (memLp_indicator_iff_restrict (measurable_strip T).nullMeasurableSet).mpr (Lp.memLp u)

def out (u : State T) : Space := (outside_zero_mem u).toLp _

theorem out_ae (u : State T) : ⇑(out u) =ᵐ[volume] (strip T).indicator ⇑u :=
  (outside_zero_mem u).coeFn_toLp

theorem out_add (u v : State T) : out (u + v) = out u + out v := by
  apply Lp.ext
  filter_upwards [out_ae (u + v),out_ae u,out_ae v,Lp.coeFn_add (out u) (out v),
    on_strip (T:=T) (Lp.coeFn_add u v)] with z hu hv hw ha he
  rw [hu,ha,Pi.add_apply,hv,hw]
  by_cases hz : z ∈ strip T
  · simp only [indicator_of_mem hz,he hz,Pi.add_apply]
  · simp [indicator_of_notMem hz]

theorem out_smul (c : ℝ) (u : State T) : out (c • u) = c • out u := by
  apply Lp.ext
  filter_upwards [out_ae (c • u),out_ae u,Lp.coeFn_smul c (out u),
    on_strip (T:=T) (Lp.coeFn_smul c u)] with z hc hu hs he
  rw [hc,hs,Pi.smul_apply,hu]
  by_cases hz : z ∈ strip T
  · simp only [indicator_of_mem hz,he hz,Pi.smul_apply]
  · simp [indicator_of_notMem hz]

theorem out_norm (u : State T) : ‖out u‖ = ‖u‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae (out_ae u),
    eLpNorm_indicator_eq_eLpNorm_restrict (measurable_strip T).nullMeasurableSet,Lp.norm_def]
  <;> rfl

/-- The domain is L² for the restricted measure itself. -/
def embed (T : ℝ≥0) : State T →ₗᵢ[ℝ] Space where
  toFun := out
  map_add' := out_add
  map_smul' := out_smul
  norm_map' := out_norm

def slabMap (T : ℝ≥0) : State T →L[ℝ] Space := (embed T).toContinuousLinearMap

scoped instance (T : ℝ≥0) : MeasurableSpace (State T) := borel _
scoped instance (T : ℝ≥0) : BorelSpace (State T) := ⟨rfl⟩
scoped instance (T : ℝ≥0) : SecondCountableTopology (State T) :=
  (embed T).isometry.isEmbedding.secondCountableTopology

theorem into_section (u : State T) :
    ∀ᵐ z : Plane ∂volume, z ∈ strip T → slabMap T u z = u z := by
  filter_upwards [out_ae u] with z hz hs
  exact hz.trans (indicator_of_mem hs _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H : ℝ≥0 → Ω → ℝ → State T}
    {M : ℝ≥0 → Ω → State T} {a : ℝ}

def push (H : ℝ≥0 → Ω → ℝ → State T) (s : ℝ≥0) (x : Ω) (y : ℝ) :=
  slabMap T (H s x y)

def process (M : ℝ≥0 → Ω → State T) (s : ℝ≥0) (x : Ω) := slabMap T (M s x)

theorem push_pred (h : Tail.Pred F H) : Tail.Pred F (push H) :=
  (slabMap T).continuous.measurable.comp h

theorem push_clock (a : ℝ) (r U : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → State T) (x : Ω) :
    Tail.clock a r U (push H) x = Tail.clock a r U H x := by
  have he (u : State T) : ‖slabMap T u‖ₑ = ‖u‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm]
    exact congrArg ENNReal.ofReal (out_norm u)
  simp only [Tail.clock,push,he]

theorem push_finite (f : ∀ᵐ x ∂P, Tail.clock a 0 T H x ≠ ∞) :
    ∀ᵐ x ∂P, Tail.clock a 0 T (push H) x ≠ ∞ := by
  filter_upwards [f] with x hx
  rwa [push_clock]

variable [F.IsComplete P] [F.IsRightContinuous] {ι : Type*} {b : HilbertBasis ι ℝ (State T)}
    {W : WhiteNoise P F} {α : Stable.Index} {L : Stable.MarkedPRM α P F}

/-- The normalized white-noise coordinates are tested against adjoint vectors.
The original process itself is mapped, without a new stochastic choice. -/
theorem move_white {h : Tail.Pred F H} {f : ∀ᵐ x ∂P, Tail.clock 2 0 T H x ≠ ∞}
    (j : Tail.Walsh W b h f M) :
    Tail.Walsh W Conv.basis (push_pred h) (push_finite f) (process M) := by
  refine ⟨fun t => (slabMap T).continuous.measurable.comp (j.1 t),
    fun x => (slabMap T).continuous.comp (j.2.1 x),?_⟩
  have eq (i : Conv.indices) : ∀ᵐ x ∂P, ∀ t,
      inner ℝ (Conv.basis i) (process M t x) =
        Tail.gaussCoord W Conv.basis (push_pred h) (push_finite f) i t x := by
    obtain ⟨p,g,hg⟩ := j.scalarize ((slabMap T).adjoint (Conv.basis i))
    have hc := local_congr_ae W p
      ((Tail.component_pred Conv.basis (push_pred h) i).timeWindow 0 T)
      g (Tail.gaussCoord_local Conv.basis (push_finite f) i) (by
        apply ae_of_all
        intro z
        simp only [ContinuousLinearMap.adjoint_inner_left,Tail.window,
          timeWindow,Tail.component,push]
        split_ifs <;> simp)
    filter_upwards [hg,hc] with x hx hy t
    have ht := hx t
    rw [ContinuousLinearMap.adjoint_inner_left] at ht
    exact ht.trans (congrArg (Real.sqrt 2 * ·) (hy t))
  exact ae_all_iff.mpr eq

theorem move_jump (h : Tail.Pred F H) (f : ∀ᵐ x ∂P, Tail.clock α.val 0 T H x ≠ ∞)
    (j : Tail.Jump b L H 0 T univ M) :
    Tail.Jump Conv.basis L (push H) 0 T univ (process M) := by
  refine ⟨fun t => (slabMap T).continuous.measurable.comp (j.1 t),
    fun x => (j.2.1 x).continuous_comp (slabMap T).continuous,fun i => ?_⟩
  have hi := j.scalarize h MeasurableSet.univ f ((slabMap T).adjoint (Conv.basis i))
  simpa only [ContinuousLinearMap.adjoint_inner_left,Tail.component,push,process] using hi

end SHEG14.Restrict.Slab
