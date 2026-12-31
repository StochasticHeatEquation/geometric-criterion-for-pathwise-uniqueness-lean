import JointTransport.FixedControl
import Actual.Weak

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity

namespace Unified.AbsorbedSpectral
open Local17 Local17.Physical
open JointTransport.Rigidity
open Theory06.Vague (density transform valueY withinY code Code compact_hull)
universe v

def sameWeakDriver (i : Option Stable.Index) (γ : ℝ)
    {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
    (μ ν : FM) (X U : Paths.Process Ω) (u v : Paths.Field Ω) : Prop :=
  match i with
  | none => ∃ W : WhiteNoise P F, Gaussian.WeakSolution W γ μ X u ∧ Gaussian.WeakSolution W γ ν U v
  | some a => ∃ D : Stable.MarkedPRM a P F,
      Stable.LocalWeakSolution D γ μ X u ∧ Stable.LocalWeakSolution D γ ν U v

/-- Same-driver pair with arbitrary deterministic finite nonnegative starts.
Unlike the later rigidity pair, no initial box or nonzero hypothesis occurs. -/
structure RawPair (i : Option Stable.Index) (γ : ℝ) where
  Ω : Type v
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [pr : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 m
  [rc : F.IsRightContinuous]
  [ic : F.IsComplete P]
  μ : FM
  ν : FM
  X : Paths.Process Ω
  U : Paths.Process Ω
  u : Paths.Field Ω
  v : Paths.Field Ω
  common : sameWeakDriver i γ P F μ ν X U u v

attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic Pair.m Pair.pr Pair.rc Pair.ic

def RawPair.ofPair {i : Option Stable.Index} {γ L : ℝ} (w : Pair.{v} i γ L) :
    RawPair.{v} i γ :=
  ⟨w.Ω,w.P,w.F,w.μ,w.ν,w.X,w.U,w.u,w.v,by
    cases i with
    | none =>
      obtain ⟨W,hx,hy⟩ := w.common
      exact ⟨W,hx.weakSolution,hy.weakSolution⟩
    | some a =>
      obtain ⟨D,hx,hy⟩ := w.common
      exact ⟨D,hx.weakSolution,hy.weakSolution⟩⟩

theorem RawPair.adapted {i : Option Stable.Index} {γ : ℝ} (w : RawPair.{v} i γ) :
    Adapted w.F w.X ∧ Adapted w.F w.U := by
  cases i with
  | none =>
    obtain ⟨W,hx,hy⟩ := w.common
    exact ⟨hx.paths.adapted,hy.paths.adapted⟩
  | some a =>
    obtain ⟨D,hx,hy⟩ := w.common
    exact ⟨hx.paths.adapted,hy.paths.adapted⟩

variable {i : Option Stable.Index} {γ k r r1 c : ℝ} {Φ : FM → ℝ}

def RawRecords (k r : ℝ) (w : RawPair.{v} i γ) (Q : ProbabilityMeasure Slice) : Prop :=
  ∃ x : w.Ω → Slice, Measurable[w.F r.toNNReal] x ∧ w.P.map x = (Q : Measure Slice) ∧
    ∀ᵐ a ∂w.P,
      density (read (x a).1.1) = (zoomed k r w.X a : Measure ℝ) ∧
      density (read (x a).1.2) = (zoomed k r w.U a : Measure ℝ) ∧
      (x a).2.1 = moment (zoomed k r w.X a) 128 ∧
      (x a).2.2 = moment (zoomed k r w.U a) 128

def error (Φ : FM → ℝ) (k c r : ℝ) (w : RawPair.{v} i γ) :=
  ∫ a, |Φ (zoomed k r w.X a) - c * Φ (zoomed k r w.U a)| ∂w.P

def errorSup (Φ : FM → ℝ) (k r r1 c : ℝ) (w : RawPair.{v} i γ) :=
  sSup ((fun s => error Φ k c s w) '' Icc r r1)

theorem RawRecords.levels_ae {w : RawPair.{v} i γ} {Q : ProbabilityMeasure Slice}
    (h : RawRecords k r w Q) : ∀ᵐ z ∂(Q : Measure Slice), z ∈ levels := by
  obtain ⟨x,hx,he,ha⟩ := h
  rw [← he]
  apply (ae_map_iff (hx.mono (w.F.le _) le_rfl).aemeasurable levels_closed.measurableSet).mpr
  filter_upwards [ha] with a h
  exact ⟨record_level h.1 h.2.2.1,record_level h.2.1 h.2.2.2⟩

theorem raw_limiting_levels {w : ℕ → RawPair.{v} i γ} {Q : ℕ → ProbabilityMeasure Slice}
    {R : ProbabilityMeasure Slice} (h : ∀ n, RawRecords k r (w n) (Q n))
    (lim : Tendsto Q atTop (𝓝 R)) :
    ∀ᵐ z ∂(R : Measure Slice), atLevel (read z.1.1) z.2.1 ∧ atLevel (read z.1.2) z.2.2 :=
  closed_support levels_closed lim fun n => (h n).levels_ae

/-- Vague coordinates of the actual scalar positive-part transform. -/
def transformedCode (γ : ℝ) (f : ℝ → ℝ) (p : Profile) : Code :=
  code (density (transform γ f (read p)))

theorem transformedCode_cont (hg : γ ∈ Ico 0 1) {f : ℝ → ℝ} (hf : control f) :
    Continuous (transformedCode γ f) := by
  rw [continuous_iff_seqContinuous]
  intro q p hp
  have pos (p : Profile) := Theory06.Vague.transform_loc hg.2 hf.1.continuous hf.2.2 (read_pos p)
  have h := Theory06.Vague.transform_limit hg.2 hg.1 hf.1.continuous hf.2.2
    (fun n => read_pos (q n)) (read_pos p) (profile_local hp)
  letI := Theory06.Vague.density_finite (pos p)
  exact (Theory06.Vague.code_vague (fun n => Theory06.Vague.density_finite (pos (q n)))).mpr
    (Theory06.Vague.local_vague (fun n => pos (q n)) (pos p) h)

theorem transformedCode_hull (hg : γ < 1) {f : ℝ → ℝ} (hf : control f)
    {p : Profile} {L : ℝ} (hp : atLevel (read p) L) :
    transformedCode γ f p ∈ Theory06.Vague.hull L := by
  have b := transform_level hg hp hf.1.continuous.measurable.aemeasurable (ae_of_all _ hf.2.2)
  letI := Theory06.Vague.density_finite b.1
  exact Theory06.Vague.truncation b.2

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.raw_limiting_levels
#print axioms Unified.AbsorbedSpectral.transformedCode_cont
#print axioms Unified.AbsorbedSpectral.transformedCode_hull
