import G19EdgeEquation
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab
open scoped CompactlySupported
attribute [local instance] batch_metric
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {U : Paths.Process Ω}
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {γ : ℝ}


open Unified.Local17.Physical
variable {Z : Paths.Process Ω} {z : Paths.Field Ω}

theorem white_edges {W : WhiteNoise P F} (hu : Gaussian.WeakSolution W γ μ U u) :
    Nonempty (Coupling.{w} none γ μ 0) ∧ Nonempty (Coupling.{w} none γ 0 μ) := by
  obtain ⟨W',B,p,_,_,h⟩ := white_start hu
  have z := zero_noise_white B hu.admissible
  have q : whitePair B W' :=
    ⟨p.1.symm,fun t => by rw [sup_comm]; exact p.2 t⟩
  have e := white_edge_out (A:=W') p h z (by simpa using h) (.inr rfl)
  have f := white_edge_out (A:=W') q z h (by simpa using h) (.inl rfl)
  constructor
  · exact ⟨{ Ω := Twice P, P := twice P, F := productF P F,
             U := process (first P) U, V := 0, u := Inclusion.field (first P) u, v := 0,
             actual := ⟨W',B,W',e⟩ }⟩
  exact ⟨{ Ω := Twice P, P := twice P, F := productF P F,
           U := 0, V := process (first P) U, u := 0, v := Inclusion.field (first P) u,
           actual := ⟨B,W',W',f⟩ }⟩

theorem marked_edges {D : MarkedPRM a P F} (hu : LocalWeakSolution D γ μ U u) :
    Nonempty (Coupling.{w} (some a) γ μ 0) ∧ Nonempty (Coupling.{w} (some a) γ 0 μ) := by
  obtain ⟨D',B,p,_,_,_,_,h⟩ := marked_start hu
  have z := zero_noise_marked B hu.admissible
  have q : markedPair B D' :=
    ⟨p.1.symm,p.2.1.symm,fun t => by rw [sup_comm]; exact p.2.2 t⟩
  obtain ⟨A,_,e⟩ := stable_from_increment p h z.paths
    (marked_edge_increment z (.inr rfl))
  obtain ⟨C,_,f⟩ := stable_from_increment q z h.paths
    (marked_edge_increment h (.inl rfl))
  constructor
  · exact ⟨{ Ω := Twice P, P := twice P, F := productF P F,
             U := process (first P) U, V := 0, u := Inclusion.field (first P) u, v := 0,
             actual := ⟨D',B,A,e⟩ }⟩
  exact ⟨{ Ω := Twice P, P := twice P, F := productF P F,
           U := 0, V := process (first P) U, u := 0, v := Inclusion.field (first P) u,
           actual := ⟨B,D',C,f⟩ }⟩

theorem gaussian_boundary (h : 1/(2:ℝ) ≤ γ ∧ γ < 1) (μ δ : FiniteMeasure ℝ)
    (he : μ = 0 ∨ δ = 0) : Nonempty (Coupling.{0} none γ μ δ) := by
  obtain ⟨Λ,l,R,hR,H,hc,hr,W,X,z,hx,_⟩ := Series.gaussian_ordered_power (fun _ : Unit =>
    μ + δ) h.1 h.2
  have hv := white_edges (hx ()).1
  rcases he with rfl|rfl
  · simpa using hv.2
  simpa using hv.1

theorem stable_boundary (h : 1/a.val ≤ γ ∧ γ < 1) (μ δ : FiniteMeasure ℝ)
    (he : μ = 0 ∨ δ = 0) : Nonempty (Coupling.{0} (some a) γ μ δ) := by
  obtain ⟨Λ,l,R,hR,H,hc,hr,D,X,z,hx,_⟩ := Series.stable_ordered_power (fun _ : Unit =>
    μ + δ) a h.1 h.2
  have hv := marked_edges (hx ()).1
  rcases he with rfl|rfl
  · simpa using hv.2
  simpa using hv.1

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.white_edges
#print axioms SHEUnified.Group19.Triangle.white_edges
#check @SHEUnified.Group19.Triangle.marked_edges
#print axioms SHEUnified.Group19.Triangle.marked_edges
#check @SHEUnified.Group19.Triangle.gaussian_boundary
#print axioms SHEUnified.Group19.Triangle.gaussian_boundary
#check @SHEUnified.Group19.Triangle.stable_boundary
#print axioms SHEUnified.Group19.Triangle.stable_boundary

