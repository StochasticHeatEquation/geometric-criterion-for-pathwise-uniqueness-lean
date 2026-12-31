import JointTransport.CoreProjection

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.JointTransport
open Stable Couple Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

universe v u
variable {Ω : Type u} {B : Type v} [m : MeasurableSpace Ω] [c : MeasurableSpace B]
    {P : Measure Ω} {R : Measure B} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {F : Filtration ℝ≥0 m} {H : Filtration ℝ≥0 c} {p : Ω → B}
    {α γ : ℝ} {a : Index} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u₀ : Paths.Field Ω}
    {W : WhiteNoise P F} {D : MarkedPRM a P F}

open SHEUnified.Group22.PathReader (leftDensity)
variable [F.IsComplete P] [F.IsRightContinuous]

/-- Realize an arbitrary usual Gaussian solution on a usual space with a
standard Borel core. Preserve both the full driver and the noise-code law. -/
theorem transfer_core_joint_white (h : Gaussian.Solution W γ μ X u₀) :
    ∃ (Δ : Type v) (_ : MeasurableSpace Δ) (Q : Measure Δ) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Δ)) (_ : G.IsComplete Q)
      (_ : G.IsRightContinuous) (V : WhiteNoise Q G) (A : Paths.Process Δ) (x : Paths.Field Δ),
      Core Q ∧ Gaussian.Solution V γ μ A x ∧
      P.map (fun w => (path μ X w,whiteSignal W w)) =
        Q.map (fun z => (path μ A z,whiteSignal V z)) ∧
      P.map (fun w => (path μ X w,whiteCode W w)) =
        Q.map (fun z => (path μ A z,whiteCode V z)) ∧
      P.map (fun w => (Real.arctan ((X 2 w).mass : ℝ),whiteCode W w)) =
        Q.map (fun z => (Real.arctan ((A 2 z).mass : ℝ),whiteCode V z)) := by
  have hd := h.paths.weakData
  obtain ⟨B,c,R,hR,H,hc,hr,p,y,V,hco,hp,_,hy,ha,he,hv⟩ :=
    core_white_driver.{v} W hd
  have hl := white_law_of_versions (path_meas hd) hp hy he hv
  have k := transfer_joint_solution_white (V:=V) h ha hl
  have hk := k.paths.weakData
  have hy' : path μ (track y) ∘ p =ᵐ[P] path μ X :=
    by
      filter_upwards [hp.quasiMeasurePreserving.ae (path_of_track hk),he] with w h1 h2
      exact h1.trans h2
  have hn := white_code_ae (W:=W) (V:=V) hv
  exact ⟨B,c,R,hR,H,hc,hr,V,track y,leftDensity (track y),hco,k,
    white_law_of_versions (path_meas hd) hp (path_meas hk) hy' hv,
    joint_map_of_versions hp (path_meas hk) (measurable_whiteCode V) hy' hn,
    mass_joint_of_versions hd hp ha (measurable_whiteCode V) he hn⟩

/-- The stable realization preserves the full random measure, all window
counts as a product-valued random element, and the countable driver code. -/
theorem transfer_core_joint_mark (h : Stable.LocalSolution D γ μ X u₀) :
    ∃ (Δ : Type v) (_ : MeasurableSpace Δ) (Q : Measure Δ) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Δ)) (_ : G.IsComplete Q)
      (_ : G.IsRightContinuous) (J : MarkedPRM a Q G) (A : Paths.Process Δ) (x : Paths.Field Δ),
      Core Q ∧ Stable.LocalSolution J γ μ A x ∧
      P.map (fun w => (path μ X w,D.N w)) = Q.map (fun z => (path μ A z,J.N z)) ∧
      P.map (fun w => (path μ X w,markSignal D w)) =
        Q.map (fun z => (path μ A z,markSignal J z)) ∧
      P.map (fun w => (path μ X w,jumpCode D w)) =
        Q.map (fun z => (path μ A z,jumpCode J z)) ∧
      P.map (fun w => (Real.arctan ((X 2 w).mass : ℝ),jumpCode D w)) =
        Q.map (fun z => (Real.arctan ((A 2 z).mass : ℝ),jumpCode J z)) := by
  have hd := h.paths.weakData
  obtain ⟨B,c,R,hR,H,hc,hr,p,y,J,hco,hp,_,hy,ha,he,hN,hj⟩ :=
    core_mark_driver.{v} D hd
  have hm : Measurable J.N := (mark_meas J).fst
  have hl := joint_map_of_versions hp hy hm he hN
  have k := transfer_joint_solution_raw_mark (J:=J) h ha hl
  have hk := k.paths.weakData
  have hy' : path μ (track y) ∘ p =ᵐ[P] path μ X :=
    by
      filter_upwards [hp.quasiMeasurePreserving.ae (path_of_track hk),he] with w h1 h2
      exact h1.trans h2
  have hn := jump_code_ae (D:=D) (J:=J) hj
  have hu := joint_map_of_versions hp (path_meas hk) hm hy' hN
  refine ⟨B,c,R,hR,H,hc,hr,J,track y,leftDensity (track y),hco,k,hu,?_,
    joint_map_of_versions hp (path_meas hk) (measurable_jumpCode J) hy' hn,
    mass_joint_of_versions hd hp ha (measurable_jumpCode J) he hn⟩
  rw [mark_versions D (path_meas hd),mark_versions J (path_meas hk),hu]

theorem transfer_core_mass_white (h : Gaussian.Solution W γ μ X u₀) :
    ∃ (Δ : Type v) (_ : MeasurableSpace Δ) (Q : Measure Δ) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Δ)) (_ : G.IsComplete Q)
      (_ : G.IsRightContinuous) (V : WhiteNoise Q G) (A : Paths.Process Δ) (x : Paths.Field Δ),
      Core Q ∧ Gaussian.Solution V γ μ A x ∧
      P.map (fun w => (Real.arctan ((X 2 w).mass : ℝ),whiteCode W w)) =
        Q.map (fun z => (Real.arctan ((A 2 z).mass : ℝ),whiteCode V z)) := by
  obtain ⟨Δ,d,Q,hQ,G,hc,hr,L,A,x,hco,k,_,_,he⟩ :=
    transfer_core_joint_white.{v} h
  exact ⟨Δ,d,Q,hQ,G,hc,hr,L,A,x,hco,k,he⟩

theorem transfer_core_mass_mark (h : Stable.LocalSolution D γ μ X u₀) :
    ∃ (Δ : Type v) (_ : MeasurableSpace Δ) (Q : Measure Δ) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace Δ)) (_ : G.IsComplete Q)
      (_ : G.IsRightContinuous) (J : MarkedPRM a Q G) (A : Paths.Process Δ) (x : Paths.Field Δ),
      Core Q ∧ Stable.LocalSolution J γ μ A x ∧
      P.map (fun w => (Real.arctan ((X 2 w).mass : ℝ),jumpCode D w)) =
        Q.map (fun z => (Real.arctan ((A 2 z).mass : ℝ),jumpCode J z)) := by
  obtain ⟨Δ,d,Q,hQ,G,hc,hr,L,A,x,hco,k,_,_,_,he⟩ :=
    transfer_core_joint_mark.{v} h
  exact ⟨Δ,d,Q,hQ,G,hc,hr,L,A,x,hco,k,he⟩

end Unified.JointTransport

#check @Unified.JointTransport.transfer_core_joint_white
#print axioms Unified.JointTransport.transfer_core_joint_white
#check @Unified.JointTransport.transfer_core_joint_mark
#print axioms Unified.JointTransport.transfer_core_joint_mark
#check @Unified.JointTransport.transfer_core_mass_white
#print axioms Unified.JointTransport.transfer_core_mass_white
#check @Unified.JointTransport.transfer_core_mass_mark
#print axioms Unified.JointTransport.transfer_core_mass_mark
