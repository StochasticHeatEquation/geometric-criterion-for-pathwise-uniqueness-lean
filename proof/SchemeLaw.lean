import Actual.JointInput

/-! 08.3--4. The index map singles out the observations used in the proof.
    The conclusion retains every other coordinate of the same arrays too. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {γ : ℝ} {k : ℕ → ℕ}
    {idx : Record} {Dn : ∀ n, Ωn n → ArrayR} {A : Ω → ArrayR} {Z : Ω → Space}

theorem gaussian_arrays (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (atomic δ (hp n)) ((B n).N ω))
      (select (atomic δ (hp n)) (intensity δ))) (ha : WhiteRecord W idx A)
    (law : TendstoInDistribution
      (fun n ω => (path (stage (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg')) ω,Dn n ω))
      atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      ApproxLaw Pn P
        (fun n => path (stage (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg')))
        Z Dn A (fun n => pre (B n) (atomic δ (hp n)) b γ
        (stage (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg'))) hw.noise ∧
      Recovered P F 2 μ v hw.noise := by
  let L := fun n => atomic δ (hp n)
  have h := white_range hg hg'
  have hγ : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  have hx (n) := stage_rep (B n) (L n) μ b (hp n) h
  have hu (n) := stage_pred (B n) (L n) μ b (hp n) h
  have eq (n) := stage_weak (B n) (L n) μ b (hp n) h
  obtain ⟨hw,hi⟩ := realized_white W b hg hg' hv (represented_local coords hz hv)
  have integral := gaussian_approx hp hk b hγ coords hx hu B hd hz hv ha hw law
  exact ⟨hw,integral,recover_limit (B := B) (Dn := Dn) (A := A) L hk b hγ coords hx hu hz hv eq hi integral⟩

theorem stable_arrays (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (truncated α (hp n)) ((B n).N ω))
      (select (truncated α (hp n)) (intensity α))) (ha : StableRecord D idx A)
    (law : TendstoInDistribution
      (fun n ω => (path (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg')) ω,Dn n ω))
      atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      ApproxLaw Pn P
        (fun n => path (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg')))
        Z Dn A (fun n => pre (B n) (truncated α (hp n)) b γ
        (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg'))) H ∧
      Recovered P F α.val μ v H := by
  let L := fun n => truncated α (hp n)
  have h := stable_range α hg hg'
  have hγ : Admissible α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  have hx (n) := stage_rep (B n) (L n) μ b (hp n) h
  have hu (n) := stage_pred (B n) (L n) μ b (hp n) h
  have eq (n) := stage_weak (B n) (L n) μ b (hp n) h
  obtain ⟨I,hi,_⟩ := stable_limit_ramps D b hg hg' hv (represented_local coords hz hv)
  let H := fun t g => I g t
  have hI : Realized P F α.val (amplitude b γ v) H := Or.inr ⟨α,D,rfl,hi⟩
  have integral := stable_approx (H := H) hp hk b hγ coords hx hu B hd hz hv ha
    (fun g hg0 => ⟨(hi g hg0).1,(hi g hg0).2.1⟩) law
  exact ⟨H,hi,integral,recover_limit (B := B) (Dn := Dn) (A := A) L hk b hγ coords hx hu hz hv eq hI integral⟩

theorem gaussian_canonical (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg'))
      atTop (fun ω => (path v ω,white W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      ApproxLaw Pn P
        (fun n => path (stage (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg')))
        (path v) (fun n => raw (B n) (atomic δ (hp n))) (white W) (fun n => pre (B n) (atomic δ (hp n)) b γ
        (stage (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg'))) hw.noise ∧
      Recovered P F 2 μ v hw.noise := by
  exact gaussian_arrays (idx := address) (Dn := (fun n => raw (B n) (atomic δ (hp n)))) (A := (white W))
    W B μ hp hk b hg hg' hv (limit_rep hv hl) (fun n => raw_record (B n) (atomic δ (hp n)))
    (white_record W) law

theorem stable_canonical (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (law : TendstoInDistribution
      (fun n => pairAt (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg'))
      atTop (fun ω => (path v ω,stable D ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      ApproxLaw Pn P
        (fun n => path (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg')))
        (path v) (fun n => raw (B n) (truncated α (hp n))) (stable D) (fun n => pre (B n) (truncated α (hp n)) b γ
        (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg'))) H ∧
      Recovered P F α.val μ v H := by
  exact stable_arrays (idx := address) (Dn := (fun n => raw (B n) (truncated α (hp n)))) (A := (stable D))
    D B μ hp hk b hg hg' hv (limit_rep hv hl) (fun n => raw_record (B n) (truncated α (hp n)))
    (stable_record D) law

#print axioms gaussian_arrays
#print axioms stable_arrays
#print axioms gaussian_canonical
#print axioms stable_canonical
end SHEClosed.Actual.PathSpace.Group08
