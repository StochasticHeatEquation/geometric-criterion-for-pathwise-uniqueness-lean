import JointTransport.MarginalCompactness
import JointTransport.PositiveProfile

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc)
open SHEClosed.Actual

universe v

variable {i : Option Stable.Index} {γ L k s : ℝ} {Ω : ℕ → Type v}
    [m : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Paths.Process (Ω n)}

theorem record_from_joint_box
    (hs : s ∈ Ioo (0:ℝ) 1)
    (h : BoxTight.Result P X (Real.toNNReal_pos.mpr hs.1) k)
    (tight : IsTightMeasureSet (range fun n => (P n).map
      (BoxTight.output (X n) (Real.toNNReal_pos.mpr hs.1) (1-s.toNNReal) k))) :
    ∃ x : ∀ n, Ω n → Profile,
      (∀ n, Measurable (x n)) ∧
      (∀ n, ∀ᵐ a ∂P n, density (read (x n a)) = (zoomed k s (X n) a : Measure ℝ)) ∧
      IsTightMeasureSet (range fun n => (P n).map (x n)) ∧
      IsTightMeasureSet (range fun n => (P n).map (stateRecord k s (X n))) := by
  let y n := BoxTight.output (X n) (Real.toNNReal_pos.mpr hs.1) (1-s.toNNReal) k
  have hy : BoxTight.TightAll P y := compactValues.of_tight h.meas tight
  let x n a := positiveProfile (y n a).1
  have mx (n) : Measurable (x n) := positiveProfile_cont.measurable.comp (h.meas n).fst
  have hb : ((1-s.toNNReal : ℝ≥0):ℝ) = 1-s := by
    rw [NNReal.coe_sub (by exact_mod_cast (show (s.toNNReal:ℝ) ≤ ((1:ℝ≥0):ℝ) by
      rw [Real.coe_toNNReal _ hs.1.le,NNReal.coe_one]; exact hs.2.le)),
      NNReal.coe_one,Real.coe_toNNReal _ hs.1.le]
  have hz (n) (a : Ω n) : BoxTight.state (X n) s.toNNReal (1-s.toNNReal) k a =
      zoomed k s (X n) a := by unfold BoxTight.state zoomed; rw [hb]
  refine ⟨x,mx,?_,(hy.image (positiveProfile_cont.comp continuous_fst)).law mx,?_⟩
  · intro n
    filter_upwards [h.repr n] with a ha
    rw [← hz,ha.1]
    exact positiveProfile_density ha.2.1
  · have ht := (hy.image (NNReal.continuous_coe.comp continuous_snd)).law
      (fun n => NNReal.continuous_coe.measurable.comp (h.meas n).snd)
    apply ht.subset
    rintro _ ⟨n,rfl⟩
    refine ⟨n,Measure.map_congr ?_⟩
    filter_upwards [h.repr n] with a ha
    exact ha.2.2.trans (congrArg (fun μ => Local17.Physical.moment μ 128) (hz n a))

/-- All original usual solutions. The only changes of coordinates are
the time coercion and the continuous map of the two L25 coordinates. -/
theorem box_marginals_actual (i : Option Stable.Index) (γ : ℝ)
    (hl : 0 < L) (hs : s ∈ Ioo (0:ℝ) 1) :
    boxMarginals.{v} i γ L (powerIndex (orderedAlpha i) γ) s := by
  intro Ω m P pr F rc ic μ X u starts same
  have ht := Real.toNNReal_pos.mpr hs.1
  have hu : s.toNNReal < 1 := by
    change (s.toNNReal:ℝ) < ((1:ℝ≥0):ℝ)
    rw [Real.coe_toNNReal _ hs.1.le,NNReal.coe_one]
    exact hs.2
  cases i with
  | none =>
    change ∀ n, ∃ W : WhiteNoise (P n) (F n),
      Gaussian.Solution W γ (μ n) (X n) (u n) ∧ Gaussian.Solution W γ (μ n) (X n) (u n) at same
    choose W hw _ using same
    have sol n := (hw n).weakSolution
    refine record_from_joint_box hs
      (BoxTight.gaussian_box_density_tightness sol hl starts ht hu) ?_
    apply (BoxTight.gaussian_all.{v} (γ:=γ) hl ht hu).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨{
      Ω := Ω n, m := m n, P := P n, prob := pr n, F := F n, rc := rc n,
      complete := ic n, W := W n, μ := μ n, X := X n, u := u n,
      start := starts n, sol := sol n },rfl⟩
  | some a =>
    change ∀ n, ∃ D : Stable.MarkedPRM a (P n) (F n),
      Stable.LocalSolution D γ (μ n) (X n) (u n) ∧
        Stable.LocalSolution D γ (μ n) (X n) (u n) at same
    choose D hd _ using same
    have sol n := (hd n).weakSolution
    refine record_from_joint_box hs
      (BoxTight.stable_box_density_tightness sol hl starts ht hu) ?_
    apply (BoxTight.stable_all.{v} (α:=a) (γ:=γ) hl ht hu).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨{
      Ω := Ω n, m := m n, P := P n, prob := pr n, F := F n, rc := rc n,
      complete := ic n, D := D n, μ := μ n, X := X n, u := u n,
      start := starts n, sol := sol n },rfl⟩

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.record_from_joint_box
#print axioms Unified.JointTransport.Rigidity.record_from_joint_box
#check @Unified.JointTransport.Rigidity.box_marginals_actual
#print axioms Unified.JointTransport.Rigidity.box_marginals_actual
