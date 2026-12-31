import DF5R4Profile

open MeasureTheory Set Filter SheTheorem Unified TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5
open Unified.Theory06.Vague (positiveL1loc)
open SHEClosed.Actual.BoxTight (LocalL1 Block Blocks measure interval TightAll)
open SHEClosed.Actual
set_option maxHeartbeats 750000


universe w
variable {Ω : ℕ → Type w} [m : ∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, Paths.Process (Ω n)}
    {s γ L k : ℝ} {j : Driver}

def zoomMarg {S : Type*} (k s : ℝ) (X : Paths.Process S) (a : S) :=
  zoomState (X s.toNNReal a) (1-s) k 0

def coordMarg {S : Type*} (k s : ℝ) (X : Paths.Process S) (a : S) :=
  heatMoment (zoomMarg k s X a) 128

def HasProfile (P : ∀ n, Measure (Ω n)) (X : ∀ n, Paths.Process (Ω n)) (k s : ℝ) : Prop :=
  ∃ x : ∀ n, Ω n → NonnegativeProfile,
    (∀ n, Measurable (x n)) ∧
    (∀ n, ∀ᵐ a ∂P n, Theory06.Vague.density (readPos (x n a)) = (zoomMarg k s (X n) a : Measure ℝ)) ∧
    IsTightMeasureSet (range fun n => (P n).map (x n)) ∧
    IsTightMeasureSet (range fun n => (P n).map (coordMarg k s (X n)))

theorem profile_of_result (hs : s ∈ Ioo (0:ℝ) 1)
    (h : BoxTight.Result P X (Real.toNNReal_pos.mpr hs.1) k) : HasProfile P X k s := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have (n : ℕ) : MeasureTheory.IsSeparable (BoxTight.measure n) := by unfold BoxTight.measure; infer_instance
  have (n : ℕ) : SecondCountableTopology (Block n) := Lp.SecondCountableTopology
  let t := s.toNNReal
  have ht : 0 < t := Real.toNNReal_pos.mpr hs.1
  let E (n) := BoxTight.output (X n) ht (1-t) k
  let x := fun n z => nonnegative (E n z).1
  have mx (n) : Measurable (x n) := nonnegative_cont.measurable.comp (h.meas n).fst
  have eq (n) (z : Ω n) : BoxTight.state (X n) t (1-t) k z = zoomMarg k s (X n) z := by
    have hb : ((1-t:ℝ≥0):ℝ) = 1-s := by
      rw [NNReal.coe_sub (Real.toNNReal_lt_one.mpr hs.2).le,NNReal.coe_one,
        Real.coe_toNNReal _ hs.1.le]
    unfold BoxTight.state
    rw [hb]
    rfl
  refine ⟨x,mx,?_,(h.tight.image (nonnegative_cont.comp continuous_fst)).law mx,?_⟩
  · intro n
    filter_upwards [h.repr n] with z hz
    rw [← eq n z]
    exact (nonnegative_recover (E n z).1 _ hz.2.1).trans hz.1.symm
  · let f := fun p : LocalL1 × ℝ≥0 => (p.2 : ℝ)
    have mf : Continuous f := NNReal.continuous_coe.comp continuous_snd
    have he (n) : (P n).map (coordMarg k s (X n)) = (P n).map (fun z => f (E n z)) := by
      apply Measure.map_congr
      filter_upwards [h.repr n] with z hz
      unfold coordMarg
      rw [← eq n z]
      exact hz.2.2.symm
    simp_rw [he]
    exact (h.tight.image mf).law (fun n => mf.measurable.comp (h.meas n))

def BoxFamily (j : Driver) (γ L k s : ℝ) : Prop :=
  ∀ (S : ℕ → Type w) [a : ∀ n, MeasurableSpace (S n)]
    (Q : ∀ n, Measure (S n)) [_pq : ∀ n, IsProbabilityMeasure (Q n)]
    (G : ∀ n, Filtration ℝ≥0 (a n)) [_rc : ∀ n, (G n).IsRightContinuous]
    [_ic : ∀ n, (G n).IsComplete (Q n)]
    (μ : ℕ → FiniteMeasure ℝ) (A : ∀ n, Paths.Process (S n)) (u : ∀ n, Paths.Field (S n)),
    (∀ n, spectralBox L (μ n)) →
    (∀ n, Coupled j (Q n) (G n) γ (μ n) (μ n) (A n) (A n) (u n) (u n)) →
    HasProfile Q A k s

theorem box_family (j : Driver) (γ : ℝ) (hl : 0 < L) (hs : s ∈ Ioo (0:ℝ) 1) :
    BoxFamily.{w} j γ L (SHEClosed.Joint.scaling j.order γ) s := by
  intro S a Q pq G rc ic μ A u m c
  have hm (n) : μ n ∈ BoxTight.K L := by
    have hm := m n
    unfold spectralBox at hm
    rw [one_div] at hm
    exact hm
  apply profile_of_result hs
  cases j with
  | white =>
    change ∀ n, ∃ W : WhiteNoise (Q n) (G n), Gaussian.Solution W γ (μ n) (A n) (u n) ∧ _ at c
    choose W hw using c
    exact BoxTight.gaussian_box_density_tightness (P:=Q) (Ω:=S) (F:=G)
      (X:=A) (u:=u) (W:=W) (fun n => (hw n).1.weakSolution)
      hl hm _ (Real.toNNReal_lt_one.mpr hs.2)
  | jump b =>
    change ∀ n, ∃ D : Stable.MarkedPRM b (Q n) (G n), Stable.LocalSolution D γ (μ n) (A n) (u n) ∧ _ at c
    choose D hd using c
    exact BoxTight.stable_box_density_tightness (P:=Q) (Ω:=S) (F:=G)
      (X:=A) (u:=u) (D:=D) (fun n => (hd n).1.weakSolution)
      hl hm _ (Real.toNNReal_lt_one.mpr hs.2)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.profile_of_result
#print axioms CriticalGeometry.DF5.profile_of_result
#check @CriticalGeometry.DF5.box_family
#print axioms CriticalGeometry.DF5.box_family
