import Unified.Local17.LateActual
import Unified.Local17.ScaledProbe

open Unified
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Physical


/-- Boundary of the positivity set of the canonical continuous density. -/
def lateBoundary (μ : FM) := frontier {x | 0 < Resolve.value μ x}

theorem lateBoundary_eq {μ : FM} {v : ℝ → ℝ≥0} (hv : Continuous v)
    (he : (μ : Measure ℝ) = Paths.densityMeasure v) :
    lateBoundary μ = frontier {x | v x = 0} := by
  have hμ : μ ∈ Shift.regularMeasures := ⟨v,hv,he⟩
  have eq := Paths.density_unique (Shift.recoveredProfile μ).continuous hv
    ((Shift.recover_spec hμ).symm.trans he)
  have h : {x | 0 < Resolve.value μ x}ᶜ = {x | v x = 0} := by
    ext x
    change ¬ 0 < Shift.recoveredProfile μ x ↔ v x = 0
    rw [eq,not_lt]
    exact ⟨fun hx => le_antisymm hx zero_le,fun hx => hx.le⟩
  rw [lateBoundary,← frontier_compl,h]

def unitBoundary : Set FM := {μ | (lateBoundary μ ∩ Ioo (-1) 1).Nonempty}

theorem boundary_test {V : Set ℝ} (hv : IsOpen V) :
    (frontier V ∩ Ioo (-1) 1).Nonempty ↔
      (Ioo (-1) 1 ∩ V).Nonempty ∧ ¬ Ioo (-1) 1 ⊆ V := by
  rw [hv.frontier_eq]
  constructor
  · rintro ⟨x,⟨h,hx⟩,hi⟩
    exact ⟨mem_closure_iff_nhds.mp h _ (isOpen_Ioo.mem_nhds hi),fun hs => hx (hs hi)⟩
  rintro ⟨h,hsub⟩
  by_contra hno
  have hcov : Ioo (-1) 1 ⊆ V ∪ (closure V)ᶜ := by
    intro x hx
    by_cases h' : x ∈ V
    · exact .inl h'
    · exact .inr fun hh => hno ⟨x,⟨hh,h'⟩,hx⟩
  obtain ⟨z,hz,hn⟩ := not_subset.mp hsub
  obtain ⟨x,_,hx,hu⟩ := isPreconnected_Ioo _ _ hv isClosed_closure.isOpen_compl
    hcov h ⟨z,hz,(hcov hz).resolve_left hn⟩
  exact hu (subset_closure hx)

theorem unitBoundary_meas : MeasurableSet unitBoundary := by
  let I := Ioo (-1:ℝ) 1
  have hi : IsOpen I := isOpen_Ioo
  let _ : LocallyCompactSpace I := hi.locallyCompactSpace
  obtain ⟨K,hK,hcov⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s:=I)).mpr inferInstance
  let B := ⋃ x : I, {f : C(ℝ,ℝ≥0) | 0 < f x}
  let A := ⋂ n, {f : C(ℝ,ℝ≥0) | MapsTo f (K n) (Ioi 0)}
  have mb : IsOpen B := isOpen_iUnion fun x =>
    isOpen_lt continuous_const (by fun_prop)
  have ma : MeasurableSet A := MeasurableSet.iInter fun n =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (hK n) isOpen_Ioi).measurableSet
  have e : unitBoundary = Shift.recoveredProfile ⁻¹' (B ∩ Aᶜ) := by
    ext μ
    let V := {x | 0 < Shift.recoveredProfile μ x}
    have hv : IsOpen V := isOpen_lt continuous_const (Shift.recoveredProfile μ).continuous
    change (frontier V ∩ I).Nonempty ↔ Shift.recoveredProfile μ ∈ B ∩ Aᶜ
    rw [boundary_test hv,mem_inter_iff,mem_compl_iff]
    apply and_congr
    · exact ⟨fun ⟨x,hx,h⟩ => mem_iUnion.mpr ⟨⟨x,hx⟩,h⟩,fun h => by
        obtain ⟨x,hx⟩ := mem_iUnion.mp h
        exact ⟨x.val,x.property,hx⟩⟩
    · apply not_congr
      change I ⊆ V ↔ Shift.recoveredProfile μ ∈ A
      rw [← hcov,iUnion_subset_iff]
      constructor
      · intro hs
        exact mem_iInter.mpr fun i => show MapsTo (Shift.recoveredProfile μ) (K i) (Ioi 0) from
          fun _ hx => hs i hx
      · intro h i x hx
        have he : MapsTo (Shift.recoveredProfile μ) (K i) (Ioi 0) := mem_iInter.mp h i
        exact he hx
  rw [e]
  exact Shift.measurable_recover (mb.measurableSet.inter ma.compl)

theorem zoom_boundary {s : ℝ} (hs : 0 < s) (k x : ℝ) {μ : FM} (hμ : μ ∈ Shift.regularMeasures) :
    lateBoundary (focus s k x μ) = (fun y => y * Real.sqrt s + x) ⁻¹' lateBoundary μ := by
  let e := (Homeomorph.mulRight₀ (Real.sqrt s) (Real.sqrt_pos.mpr hs).ne').trans
    (Homeomorph.addRight x)
  have h : {y | 0 < Resolve.value (focus s k x μ) y} = e ⁻¹' {y | 0 < Resolve.value μ y} := by
    ext y
    change 0 < Resolve.value (focus s k x μ) y ↔ 0 < Resolve.value μ (y * Real.sqrt s + x)
    rw [Rescale.zoomValue hs k x hμ, mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hs _)]
  exact (congrArg frontier h).trans (e.preimage_frontier _).symm

theorem unitBoundary_iff {s : ℝ} (hs : 0 < s) (k x : ℝ) {μ : FM} (hμ : μ ∈ Shift.regularMeasures) :
    focus s k x μ ∈ unitBoundary ↔
      (lateBoundary μ ∩ Ioo (x - Real.sqrt s) (x + Real.sqrt s)).Nonempty := by
  have hp := Real.sqrt_pos.mpr hs
  change (lateBoundary (focus s k x μ) ∩ Ioo (-1) 1).Nonempty ↔ _
  rw [zoom_boundary hs k x hμ]
  constructor
  · rintro ⟨y,hy,hlo,hhi⟩
    exact ⟨y * Real.sqrt s + x,hy,by nlinarith,by nlinarith⟩
  · rintro ⟨y,hy,hlo,hhi⟩
    refine ⟨(y-x)/Real.sqrt s,?_,(lt_div_iff₀ hp).mpr (by linarith),
      (div_lt_iff₀ hp).mpr (by linarith)⟩
    change (y-x)/Real.sqrt s * Real.sqrt s + x ∈ lateBoundary μ
    rwa [div_mul_cancel₀ _ hp.ne',sub_add_cancel]

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {p : Measure Ω} {G : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {K : Law} {k b M C D r : ℝ} {F : Filtration ℕ m}

def terminalBoundary (X : Paths.Process Ω) (ω : Ω) := lateBoundary (X 1 ω)

theorem terminal_readout {α : ℝ} {u : Paths.Field Ω}
    (hX : realizedHeat K α (Cover11.translated 0) p G X u) (hb : 0 < b) (k : ℝ)
    (n : ℕ) (j : Fin (Cover11.number b n)) :
    Cover11.hit (terminalBoundary X) (Cover11.window b n j) =ᵐ[p]
      (fun ω => focus (b^n) k (Cover11.center b n j) (X 1 ω)) ⁻¹' unitBoundary := by
  obtain ⟨f,_,hf⟩ := hX.1.fixed 1 one_pos
  filter_upwards [hf] with ω hw
  have hμ : X 1 ω ∈ Shift.regularMeasures := ⟨f ω,hw⟩
  exact (unitBoundary_iff (pow_pos hb n) k (Cover11.center b n j) hμ).symm

def HOne (K : Law) (μ : FM) : ℝ := (K 1 μ).real unitBoundary

theorem HOne_meas (K : Law) : Measurable (HOne K) :=
  ((K 1).measurable_coe unitBoundary_meas).ennreal_toReal

theorem boundary_visits [IsProbabilityMeasure p]
    {α γ : ℝ} (actual : actualLaw.{v} K α γ) (hk : k = powerIndex α γ)
    {u : Paths.Field Ω} (hX : realizedHeat K α (Cover11.translated 0) p G X u)
    (past : ∀ i, F i = G (1-b^i).toNNReal)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (hm : 0 < M) (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : r ∈ Icc (Real.sqrt b) 1)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ)
    (upper : ∀ μ, HOne K μ ≤ D * lateV μ) :
    (∀ i j, MeasurableSet[F i] (visitEvent k b M X i j)) ∧
    ∀ᵐ ω ∂p, ω ∈ Cover11.hit (terminalBoundary X) (Icc (-1) 1) →
      ∃ᶠ i in atTop, ∃ j, ω ∈ visitEvent k b M X i j := by
  let _ : IsMarkovKernel (K 1) := atStart.markov (actual_states actual).1 1
  refine actual_visits actual hk hX past hb hm hc hd hr off hg unitBoundary_meas
    (terminal_readout hX hb.1 k) ?_
  intro μ
  have h := ENNReal.ofReal_le_ofReal (upper μ)
  rwa [HOne,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h

end Unified.Local17.Physical

#check Unified.Local17.Physical.lateBoundary
#print axioms Unified.Local17.Physical.lateBoundary
#check Unified.Local17.Physical.lateBoundary_eq
#print axioms Unified.Local17.Physical.lateBoundary_eq
#check Unified.Local17.Physical.unitBoundary
#print axioms Unified.Local17.Physical.unitBoundary
#check Unified.Local17.Physical.boundary_test
#print axioms Unified.Local17.Physical.boundary_test
#check Unified.Local17.Physical.unitBoundary_meas
#print axioms Unified.Local17.Physical.unitBoundary_meas
#check Unified.Local17.Physical.zoom_boundary
#print axioms Unified.Local17.Physical.zoom_boundary
#check Unified.Local17.Physical.unitBoundary_iff
#print axioms Unified.Local17.Physical.unitBoundary_iff
#check Unified.Local17.Physical.terminalBoundary
#print axioms Unified.Local17.Physical.terminalBoundary
#check Unified.Local17.Physical.terminal_readout
#print axioms Unified.Local17.Physical.terminal_readout
#check Unified.Local17.Physical.HOne
#print axioms Unified.Local17.Physical.HOne
#check Unified.Local17.Physical.HOne_meas
#print axioms Unified.Local17.Physical.HOne_meas
#check Unified.Local17.Physical.boundary_visits
#print axioms Unified.Local17.Physical.boundary_visits
