import Actual.Polish
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

abbrev H (T : ℕ) := Lp ℝ 2 (Clock.spaceTime T)
instance stripSF (T : ℕ) : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance

scoped instance hborel (T : ℕ) : MeasurableSpace (H T) := borel _
scoped instance hBorel (T : ℕ) : BorelSpace (H T) := ⟨rfl⟩
scoped instance hsep (T : ℕ) : SecondCountableTopology (H T) := by
  let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : IsSeparable (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  exact Lp.SecondCountableTopology

def kernel (T : ℕ) (s : ℝ≥0) (x : ℝ) : H T :=
  (PathSpace.point_lp s T x (Or.inr rfl)).toLp _

theorem kernel_ae (T : ℕ) (s : ℝ≥0) (x : ℝ) :
    (kernel T s x : Plane → ℝ) =ᵐ[Clock.spaceTime T]
      fun z => heatKernel (z.1 - s) (x-z.2) := by
  refine (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← neg_sub x z.2,heatKernel_neg]

theorem le_plane (T : ℕ) : Clock.spaceTime T ≤ (volume : Measure Plane) := by
  rw [on_strip]
  exact Measure.restrict_le_self

theorem kernel_atom (T : ℕ) (s : ℝ≥0) (x : ℝ) :
    (kernel T s x : Plane → ℝ) =ᵐ[Clock.spaceTime T] (Conv.atom ((T:ℝ≥0)+1) s x : Plane → ℝ) := by
  have ht : ∀ᵐ z ∂Clock.spaceTime T, z.1 ∈ Ioc (0:ℝ) ((T:ℝ≥0):ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [kernel_ae T s x,ht,ae_mono (le_plane T) (Conv.atom_ae ((T:ℝ≥0)+1) s x)]
    with z hk hz ha
  have h : z.1 < (((T:ℝ≥0)+1:ℝ≥0):ℝ) := by push_cast; simpa using lt_of_le_of_lt hz.2 (lt_add_one _)
  rw [hk,ha]
  by_cases hu : (s:ℝ) < z.1
  · rw [ite_eq_left ⟨hu,h⟩]
  simp [hu,heatKernel,mt sub_pos.mp hu]

theorem kernel_bounded (T : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ s x, ‖kernel T s x‖ ≤ R := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd ((T:ℝ≥0)+1)
  refine ⟨C,(norm_nonneg _).trans (hC 0 0),fun s x => le_trans ?_ (hC s x)⟩
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (kernel_atom T s x)]
  exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ (le_plane T))

theorem kernel_cont (T : ℕ) : Continuous (Function.uncurry (kernel T)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,x⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp ((Conv.continuous_atom ((T:ℝ≥0)+1)).tendsto (s,x)))
  rintro ⟨t,y⟩
  simp only [Function.uncurry,Lp.dist_def]
  rw [eLpNorm_congr_ae ((kernel_atom T t y).sub (kernel_atom T s x))]
  exact ENNReal.toReal_mono ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ (le_plane T))

def deterministic (T : ℕ) (μ : FiniteMeasure ℝ) {k : ℕ} (hk : 0 < k) : H T :=
  (PathSpace.heat_lp μ (d:=1/(k:ℝ)) (by positivity) T (Or.inr rfl)).toLp _

theorem deterministic_ae (T : ℕ) (μ : FiniteMeasure ℝ) (hk : 0 < k) :
    (deterministic T μ hk : Plane → ℝ) =ᵐ[Clock.spaceTime T]
    fun z => HeatStart.evolve μ (z.1 + 1/(k:ℝ)) z.2 := MemLp.coeFn_toLp _

end SHEClosed.Actual.Tight
