import SchemeMildLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem Group17.StableArray

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space}

section Versions
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {Yn Yn' : ∀ n, Ωn n → Y} {A A' : Ω → Y}
    {Jn : ∀ n, Test → Ωn n → ℝ} {H : ℝ≥0 → Test → Ω → ℝ}

/-- A change of version only in the data coordinates leaves the input pair intact. -/
theorem pair_law_congr
    (law : TendstoInDistribution (fun n ω => (X n ω,Yn n ω)) atTop
      (fun ω => (Z ω,A ω)) Pn P)
    (hn : ∀ n, Yn n =ᵐ[Pn n] Yn' n) (h : A =ᵐ[P] A') :
    TendstoInDistribution (fun n ω => (X n ω,Yn' n ω)) atTop
      (fun ω => (Z ω,A' ω)) Pn P :=
  law.congr (fun n => (hn n).mono fun ω e => congrArg (fun y => (X n ω,y)) e)
    (h.mono fun ω e => congrArg (fun y => (Z ω,y)) e)

/-- Return the result with the original versions, keeping both field and integral. -/
theorem FullLaw.congr_arrays (law : FullLaw Pn P X Z Yn A Jn H)
    (hn : ∀ n, Yn n =ᵐ[Pn n] Yn' n) (h : A =ᵐ[P] A') :
    FullLaw Pn P X Z Yn' A' Jn H := by
  intro N hN g hg hpg
  exact (law N hN g hg hpg).congr
    (fun n => (hn n).mono fun ω e => congrArg (fun y => ((X n ω,y),Jn n g ω)) e)
    (h.mono fun ω e => congrArg (fun y => ((Z ω,y),H N g ω)) e)

end Versions

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem white_versions (W : WhiteNoise P F) {A : Ω → Sheets}
    (h : ∀ i : Sheet .all, ∀ᵐ ω ∂P, A ω i = Real.sqrt 2 * W.value
      ((rationalCell i).rectangle (startQ i.1) (stopQ i.1)) ω) :
    A =ᵐ[P] whiteSheet W :=
  (ae_all_iff.mpr h).mono fun _ e => funext e

omit [F.IsRightContinuous] in
/-- Individual realizations of the compensated boxes and raw marked counts
give an a.s. version of the whole product, even with different box versions. -/
theorem stable_versions (D : MarkedPRM α P F) {A : Ω → JointData}
    (hs : ∀ i : Sheet .all, ∃ I, Compensated D
      (fun z : Ω × Point => boxMark (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2 z.2) I ∧
      ∀ᵐ ω ∂P, (A ω).1 i = I (stopQ i.1) ω)
    (hc : ∀ i : Address .all, ∀ᵐ ω ∂P, (A ω).2 i = pointCounts (D.N ω) i) :
    A =ᵐ[P] fullArray D .all := by
  have h (i : Sheet .all) : ∀ᵐ ω ∂P, (A ω).1 i = (fullArray D .all ω).1 i := by
    obtain ⟨I,hi,e⟩ := hs i
    have hu := hi.unique (exists_box D (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2).choose_spec
    filter_upwards [e,hu] with ω hω hv
    exact hω.trans (hv _)
  filter_upwards [ae_all_iff.mpr h,ae_all_iff.mpr hc,count_versions D] with ω hω h' e
  exact Prod.ext (funext hω) ((funext h').trans e)

variable {u : ∀ n, Paths.Field (Ωn n)}

theorem gaussian_version_mild (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (he : ∀ n, StageMild (Pn n) μ (k n) (Driven.observed (B n) (atomic δ (hp n)))
      (select (atomic δ (hp n)) (intensity δ)) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    {A : Ω → Sheets}
    (h : ∀ i : Sheet .all, ∀ᵐ ω ∂P, A ω i = Real.sqrt 2 * W.value
      ((rationalCell i).rectangle (startQ i.1) (stopQ i.1)) ω)
    (law : TendstoInDistribution
      (fun n ω => (path (u n) ω,finiteSheet (B n) (atomic δ (hp n)) ω))
      atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P (fun n => path (u n)) Z
        (fun n => finiteSheet (B n) (atomic δ (hp n))) A
        (fun n => pre (B n) (atomic δ (hp n)) b γ (u n)) hw.noise ∧
      Recovered P F 2 μ v hw.noise := by
  have ha := white_versions W h
  obtain ⟨hw,hL,hr⟩ := gaussian_mild W B μ hp hk b hg hg' hu he hv hz
    (pair_law_congr law (fun _ => EventuallyEq.rfl) ha)
  exact ⟨hw,hL.congr_arrays (fun _ => EventuallyEq.rfl) ha.symm,hr⟩

theorem stable_version_mild (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (he : ∀ n, StageMild (Pn n) μ (k n) (Driven.observed (B n) (truncated α (hp n)))
      (select (truncated α (hp n)) (intensity α)) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (C : ∀ n, Ωn n → Counts)
    {A : Ω → JointData}
    (hs : ∀ i : Sheet .all, ∃ I, Compensated D
      (fun z : Ω × Point => boxMark (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2 z.2) I ∧
      ∀ᵐ ω ∂P, (A ω).1 i = I (stopQ i.1) ω)
    (hc : ∀ i : Address .all, ∀ᵐ ω ∂P, (A ω).2 i = pointCounts (D.N ω) i)
    (law : TendstoInDistribution
      (fun n ω => (path (u n) ω,(finiteSheet (B n) (truncated α (hp n)) ω,C n ω)))
      atTop (fun ω => (Z ω,A ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      FullLaw Pn P (fun n => path (u n)) Z
        (fun n ω => (finiteSheet (B n) (truncated α (hp n)) ω,C n ω))
        A
        (fun n => pre (B n) (truncated α (hp n)) b γ (u n)) H ∧
      Recovered P F α.val μ v H := by
  have ha := stable_versions D hs hc
  obtain ⟨H,hH,hL,hr⟩ := stable_mild D B μ hp hk b hg hg' hu he hv hz C
    (pair_law_congr law (fun _ => EventuallyEq.rfl) ha)
  exact ⟨H,hH,hL.congr_arrays (fun _ => EventuallyEq.rfl) ha.symm,hr⟩

end SHEClosed.Actual.PathSpace.Group08

#print axioms SHEClosed.Actual.PathSpace.Group08.pair_law_congr
#print axioms SHEClosed.Actual.PathSpace.Group08.FullLaw.congr_arrays
#print axioms SHEClosed.Actual.PathSpace.Group08.white_versions
#print axioms SHEClosed.Actual.PathSpace.Group08.stable_versions
#print axioms SHEClosed.Actual.PathSpace.Group08.gaussian_version_mild
#print axioms SHEClosed.Actual.PathSpace.Group08.stable_version_mild
