import Unified.DotTakeover.GroupBoxCoordinate
import Actual.Subsequence

/- Joint law of the rescaled density and Y128 on the original spaces.
   The arbitrary index can range over solutions on different filtered
   spaces. Pairing below keeps the actual joint law on each space. -/
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxTight

open Unified.Local17.Physical (FM moment focus_meas moment_meas)
open SHEClosed.Joint (scaling)

instance localT2 : T2Space LocalL1 :=
  inferInstanceAs (T2Space {v : Blocks // v ∈ consistent})

instance localSecond : SecondCountableTopology LocalL1 := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have (n : ℕ) : MeasureTheory.IsSeparable (measure n) := by unfold measure; infer_instance
  have (n : ℕ) : SecondCountableTopology (Block n) := Lp.SecondCountableTopology
  exact inferInstanceAs (SecondCountableTopology {v : Blocks // v ∈ consistent})

variable {J : Type*} {Ω : J → Type*} [m : ∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} {X Z : ∀ i, Paths.Process (Ω i)}
    {T b : ℝ≥0} {L k H γ : ℝ}

theorem TightAll.law {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] {Y : ∀ i, Ω i → E}
    (h : TightAll P Y) (hm : ∀ i, Measurable (Y i)) :
    IsTightMeasureSet (Set.range fun i => (P i).map (Y i)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨A,hA,hu⟩ := h ε hε
  refine ⟨A,hA,?_⟩
  rintro _ ⟨i,rfl⟩
  rw [Measure.map_apply (hm i) hA.measurableSet.compl]
  exact hu i

structure Result (P : ∀ i, Measure (Ω i)) (X : ∀ i, Paths.Process (Ω i))
    (ht : 0 < T) (k : ℝ) : Prop where
  meas : ∀ i, Measurable (output (X i) ht (1-T) k)
  repr : ∀ i, ∀ᵐ w ∂P i,
    (state (X i) T (1-T) k w : Measure ℝ) =
      Paths.densityMeasure (density (X i) ht (1-T) k w) ∧
    (∀ n, ((output (X i) ht (1-T) k w).1.val n : ℝ → ℝ) =ᵐ[measure n]
      field (X i) ht (1-T) k w) ∧
    ((output (X i) ht (1-T) k w).2 : ℝ) = moment (state (X i) T (1-T) k w) 128
  tight : TightAll P (fun i => output (X i) ht (1-T) k)

theorem Result.law {ht : 0 < T} (h : Result P X ht k) :
    IsTightMeasureSet (Set.range fun i => (P i).map (output (X i) ht (1-T) k)) :=
  h.tight.law h.meas

theorem Result.marginals {ht : 0 < T} (h : Result P X ht k) :
    IsTightMeasureSet (Set.range fun i =>
      (P i).map (fun w => (output (X i) ht (1-T) k w).1)) ∧
    IsTightMeasureSet (Set.range fun i =>
      (P i).map (fun w => (output (X i) ht (1-T) k w).2)) :=
  ⟨(h.tight.image continuous_fst).law (fun i => (h.meas i).fst),
    (h.tight.image continuous_snd).law (fun i => (h.meas i).snd)⟩

theorem Result.pairs {ht : 0 < T} (h : Result P X ht k) (g : Result P Z ht k) :
    IsTightMeasureSet (Set.range fun i => (P i).map
      (fun w => (output (X i) ht (1-T) k w,output (Z i) ht (1-T) k w))) :=
  (h.tight.pair g.tight).law (fun i => (h.meas i).prodMk (g.meas i))

variable [∀ i, IsProbabilityMeasure (P i)] {F : ∀ i, Filtration ℝ≥0 (m i)}
    [∀ i, (F i).IsComplete (P i)] {μ : J → FM}

theorem assemble (hx : ∀ i, μ i ∈ K L)
    (had : ∀ i, Adapted (F i) (X i))
    (hp : ∀ i, Probe (P i) (X i) (μ i) T)
    (ht : 0 < T) (ht' : T < 1) (hH : 0 < H)
    (h : ∀ n, ∃ C, ∀ i, BoxClock.Statement (P i) (F i) (X i) ht (interval n) H C)
    (k : ℝ) : Result P X ht k := by
  let b : ℝ≥0 := 1-T
  have hb : 0 < b := tsub_pos_of_lt ht'
  have hb' : b ≤ 1 := tsub_le_self
  have he : (T:ℝ) + b = 1 := by
    have e : T + b = 1 := add_tsub_cancel_of_le ht'.le
    exact_mod_cast e
  obtain ⟨_,h0⟩ := h 0
  refine ⟨fun i => output_meas (h0 i) (had i) hb k,?_,?_⟩
  · intro i
    filter_upwards [density_id (h0 i) hb k,field_integrable (h0 i) hb k] with w hw hi
    exact ⟨hw,pack_ae hi,Real.coe_toNNReal _ (moment_ge_zero _ _)⟩
  have hu : TightAll P (fun i w => pack (field (X i) ht b k w)) := by
    apply tight_local (f := fun i => field (X i) ht b k) hH
    intro n
    obtain ⟨C,hC⟩ := h n
    refine ⟨(b:ℝ)^(-k)*|C|,mul_nonneg (Real.rpow_nonneg b.val_nonneg _) (abs_nonneg _),
      fun i => NNReal.continuous_coe.measurable.comp (density_joint (hC i) b k),
      fun i => field_integrable (hC i) hb k,fun i _ hx => field_mean (hC i) hb' k hx,
      fun i _ hx _ hy hd => field_diff (hC i) hb' k hH hx hy hd⟩
  have hy : TightAll P (fun i w => moment (state (X i) T b k w) 128) := by
    refine all_moment (B := ENNReal.ofReal ((b:ℝ)^(-k) * (Real.sqrt 128 * L)))
      ENNReal.ofReal_ne_top ?_ (fun i =>
        zoom_estimate (hp i) (hx i) ht hb he k)
    intro i
    have hm : Measurable (X i T) := (had i).measurable
    exact ((moment_meas (by norm_num : (0:ℝ)<128)).comp
      ((focus_meas b k 0).comp hm)).eNorm.aemeasurable
  exact hu.pair (hy.image continuous_real_toNNReal)

variable [∀ i, (F i).IsRightContinuous] {u : ∀ i, Paths.Field (Ω i)}
    {W : ∀ i, WhiteNoise (P i) (F i)} {α : Stable.Index}
    {D : ∀ i, Stable.MarkedPRM α (P i) (F i)}

theorem gaussian_box_density_tightness
    (sol : ∀ i, Gaussian.WeakSolution (W i) γ (μ i) (X i) (u i))
    (_hL : 0 < L) (hx : ∀ i, μ i ∈ K L) (ht : 0 < T) (ht' : T < 1) :
    Result P X ht (scaling 2 γ) := by
  refine assemble (F:=F) (X:=X) (μ:=μ) hx (fun i => (sol i).paths.adapted)
    (fun i _ hs => ⟨((gaussian_terminal (sol i) (ht.trans hs)).2 0).1.before T hs,
      gaussian_before (sol i) hs 0⟩)
    ht ht' (by norm_num : (0:ℝ) < (1/2)/2) ?_ _
  intro n
  exact ⟨_,fun i => BoxClock.gaussian_box_spatial_increments (sol i) (hx i).2 ht ht'
    (interval_compact n) (by norm_num : (0:ℝ) < 1/2) (by norm_num)⟩

theorem stable_box_density_tightness
    (sol : ∀ i, Stable.LocalWeakSolution (D i) γ (μ i) (X i) (u i))
    (_hL : 0 < L) (hx : ∀ i, μ i ∈ K L) (ht : 0 < T) (ht' : T < 1) :
    Result P X ht (scaling α.val γ) := by
  have ha := zero_lt_one.trans α.property.1
  refine assemble (F:=F) (X:=X) (μ:=μ) hx (fun i => (sol i).paths.adapted)
    (fun i _ hs => ⟨((stable_terminal (sol i) (ht.trans hs)).2 0).1.before T hs,
      stable_before (sol i) hs 0⟩)
    ht ht' (by positivity : (0:ℝ) < (1/2)/α.val) ?_ _
  intro n
  exact ⟨_,fun i => BoxClock.stable_box_spatial_increments (sol i) (hx i).2 ht ht'
    (interval_compact n) (by norm_num : (0:ℝ) < 1/2)
    (lt_min (by linarith [α.property.1]) (by linarith [α.property.2]))⟩

end SHEClosed.Actual.BoxTight
#print axioms SHEClosed.Actual.BoxTight.gaussian_box_density_tightness
#print axioms SHEClosed.Actual.BoxTight.stable_box_density_tightness
#print axioms SHEClosed.Actual.BoxTight.Result.law
#print axioms SHEClosed.Actual.BoxTight.Result.marginals
#print axioms SHEClosed.Actual.BoxTight.Result.pairs
