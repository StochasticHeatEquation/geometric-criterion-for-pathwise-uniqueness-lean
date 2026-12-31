import G19TwoDrivers
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open Unified.Local17.Physical TopologicalSpace
universe v
variable {i : Option Stable.Index} {γ : ℝ} {μ δ : FiniteMeasure ℝ}

theorem zero_lower {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {U : Paths.Process Ω} (h : orderedWeak i γ P F 0 U) :
    ∀ᵐ w ∂P, ∀ t, U t w = 0 := by
  have init : (∀ᵐ w ∂P, U 0 w = 0) ∧ ∀ᵐ w ∂P, IsCadlag (fun t => U t w) := by
    cases i with
    | none =>
      obtain ⟨_,_,sol⟩ := h
      exact ⟨sol.paths.initial,sol.paths.cadlag⟩
    | some a =>
      obtain ⟨_,_,sol⟩ := h
      exact ⟨sol.paths.initial,sol.paths.cadlag⟩
  have r := (ordered_readings h).1
  have fix (t : ℝ≥0) : ∀ᵐ w ∂P, U t w = 0 := by
    rcases t.coe_nonneg.eq_or_lt with eq|ht
    · rw [show t = 0 from NNReal.eq eq.symm]
      exact init.1
    have hz : ∫ w, endRead U t univ w ∂P = 0 := by
      have g := r.mean 0 t le_rfl ht univ MeasurableSet.univ univ MeasurableSet.univ
      rw [setIntegral_univ,setIntegral_univ] at g
      refine g.symm.trans ((integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (by simp))
      filter_upwards [init.1] with w hw
      simp [heatAt,hw,Theory03.Forward.gapPair]
    have h0 := (integral_eq_zero_iff_of_nonneg (fun w => show 0 ≤ endRead U t univ w from
      measureReal_nonneg) (r.terminal t ht univ MeasurableSet.univ)).mp hz
    filter_upwards [h0] with w hw
    change (U (t:ℝ).toNNReal w).toMeasure.real univ = 0 at hw
    rw [Real.toNNReal_coe,Measure.real,ENNReal.toReal_eq_zero_iff] at hw
    exact FiniteMeasure.toMeasure_injective
      (Measure.measure_univ_eq_zero.mp (hw.resolve_right (measure_ne_top _ _)))
  filter_upwards [init.2,ae_all_iff.mpr fun n => fix (denseSeq ℝ≥0 n)] with w hc hw t
  apply tendsto_nhds_unique_of_frequently_eq (hc.isRightContinuous t)
    (tendsto_const_nhds (x:=(0:FiniteMeasure ℝ)))
  apply frequently_iff.mpr
  intro A hA
  obtain ⟨s,hs,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hA
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show t < s from hs))
  exact ⟨_,hsub hn,hw n⟩

def Realized (i : Option Stable.Index) (γ : ℝ)
    {Ω : Type v} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous] [F.IsComplete P]
    (μ δ : FiniteMeasure ℝ) (U V : Paths.Process Ω) (u v : Paths.Field Ω) : Prop :=
  match i with
  | none => ∃ W B A : WhiteNoise P F, WhiteOutput W B A γ μ δ U V u v
  | some a => ∃ D B A : MarkedPRM a P F, MarkedOutput D B A γ μ δ U V u v

structure Coupling (i : Option Stable.Index) (γ : ℝ) (μ δ : FiniteMeasure ℝ) where
  Ω : Type v
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [pr : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 m
  [rc : F.IsRightContinuous]
  [ic : F.IsComplete P]
  U : Paths.Process Ω
  V : Paths.Process Ω
  u : Paths.Field Ω
  v : Paths.Field Ω
  actual : Realized i γ P F μ δ U V u v

def Coupling.ordered (c : Coupling.{v} i γ μ δ) : OrderedWeakPair.{v} i γ μ δ := by
  letI := c.m
  letI := c.pr
  letI := c.rc
  letI := c.ic
  have d : orderedWeak i γ c.P c.F μ c.U ∧ orderedWeak i γ c.P c.F (μ+δ) (c.U+c.V) ∧
      Adapted c.F c.V := by
    have hc := c.actual
    cases i with
    | none =>
      obtain ⟨W,B,A,h⟩ := hc
      exact ⟨⟨W,c.u,h.lower⟩,⟨A,c.u+c.v,h.upper⟩,h.paths.adapted⟩
    | some a =>
      obtain ⟨D,B,A,h⟩ := hc
      exact ⟨⟨D,c.u,h.lower⟩,⟨A,c.u+c.v,h.upper⟩,h.paths.adapted⟩
  classical
  refine { Ω := c.Ω, P := c.P, F := c.F, X := c.U+c.V, U := if μ = 0 then 0 else c.U,
           Z := c.V, upper := d.2.1, lower := ?_, adapted := d.2.2, split := ?_ }
  · by_cases e : μ = 0
    · exact Or.inr ⟨e,if_pos e⟩
    rw [if_neg e]
    exact Or.inl ⟨e,d.1⟩
  by_cases e : μ = 0
  · rw [if_pos e]
    filter_upwards [zero_lower (e ▸ d.1 : orderedWeak i γ c.P c.F 0 c.U)] with w hw t
    change c.U t w + c.V t w = (0 : FiniteMeasure ℝ) + c.V t w
    rw [hw]
  rw [if_neg e]
  exact ae_of_all _ fun _ _ => rfl

theorem Coupling.same_increment (c : Coupling.{v} i γ μ δ) :
    c.ordered.Z = c.V := rfl

def FullCouplings (i : Option Stable.Index) (γ : ℝ) :=
  ∀ μ δ : FiniteMeasure ℝ, Nonempty (Coupling.{v} i γ μ δ)

def family (h : FullCouplings.{v} i γ) : OrderedWeakFamily.{v} i γ :=
  fun μ δ _ => (Classical.choice (h μ δ)).ordered

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.zero_lower
#print axioms SHEUnified.Group19.Triangle.zero_lower
#check @SHEUnified.Group19.Triangle.Realized
#print axioms SHEUnified.Group19.Triangle.Realized
#check @SHEUnified.Group19.Triangle.Coupling
#print axioms SHEUnified.Group19.Triangle.Coupling
#check @SHEUnified.Group19.Triangle.Coupling.ordered
#print axioms SHEUnified.Group19.Triangle.Coupling.ordered
#check @SHEUnified.Group19.Triangle.Coupling.same_increment
#print axioms SHEUnified.Group19.Triangle.Coupling.same_increment
#check @SHEUnified.Group19.Triangle.FullCouplings
#print axioms SHEUnified.Group19.Triangle.FullCouplings
#check @SHEUnified.Group19.Triangle.family
#print axioms SHEUnified.Group19.Triangle.family

