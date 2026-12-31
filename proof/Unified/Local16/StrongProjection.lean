import Unified.Local16.StrongScan
import Unified.Local16.StrongWindow
import Unified.Local16.StrongConditional

/- The choice of heat windows and their norms is deterministic. This file
contains the measure argument common to both original driving noises. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance Projection_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {E : Type*} [MeasurableSpace E] {ρ : Measure E} {f : Reader E}
    {a γ : ℝ} {b : Fixed a} {ξ : Ω → State} {N : Ω → E} {X : Ω → Cad}
    {T : ℝ≥0}

structure Schedule (b : Fixed a) (γ : ℝ) (T : ℝ≥0) where
  h : ℝ≥0
  n : ℕ
  short : factor a * b.coeff γ T h < 1
  cover : T ≤ n*h

theorem schedule_exists (b : Fixed a) (ha : 0 < a) (ha' : a ≤ 2) (γ : ℝ) (T : ℝ≥0) :
    Nonempty (Schedule b γ T) := by
  obtain ⟨h,hp,hs⟩ := short_lag b ha ha' γ T
  obtain ⟨n,hn⟩ := exists_nat_gt (T/h)
  exact ⟨⟨h,n,hs,((div_lt_iff₀ hp).mp hn).le⟩⟩

def Schedule.C (s : Schedule b γ T) :=
  amp (factor a * b.coeff γ T T) (factor a * b.coeff γ T s.h) s.n

def Schedule.start (s : Schedule b γ T) := heatGrid T s.h s.n

theorem Schedule.finite (s : Schedule b γ T) (ha : 0 < a) (ha' : a ≤ 2) :
    s.C ≠ ∞ := amp_fin (ENNReal.mul_ne_top (factor_fin _) (coeff_fin _ ha ha' _ _ _)) s.short _

theorem Schedule.start_meas (s : Schedule b γ T) :
    Measurable s.start := heatGrid_meas _ _ _

def Price (s : Schedule b γ T) (μ : State) (ν : State) :=
  s.C * edist (s.start ν) (s.start μ)

theorem price_meas (s : Schedule b γ T) (μ : State) : Measurable (Price s μ) :=
  (s.start_meas.edist measurable_const).const_mul s.C

def Comparison (P : Measure Ω) (ξ : Ω → State) (N : Ω → E) (X : Ω → Cad)
    (b : Fixed a) (γ : ℝ) (ρ : Measure E) (f : Reader E) : Prop :=
  P.map N = ρ ∧ ∀ T, ∀ s : Schedule b γ T, ∀ μ : State,
    (∫⁻ w, readCost T (X w) (f (μ,N w)) ∂P) ≤ ∫⁻ w, Price s μ (ξ w) ∂P

theorem cost_meas (hx : Measurable X) (hn : Measurable N) (hf : Measurable f)
    (T : ℝ≥0) (μ : State) :
    Measurable (fun w => readCost T (X w) (f (μ,N w))) :=
  (readCost_meas T).comp (hx.prodMk (hf.comp (measurable_const.prodMk hn)))

omit [IsProbabilityMeasure P] in
theorem density_congr {A : Paths.Process Ω} {u : Paths.Field Ω}
    (hd : Paths.RepresentsLeft P A u)
    (he : ∀ᵐ w ∂P, ∀ t, (X w).val t = A t w) :
    Paths.RepresentsLeft P (fun t w => (X w).val t) u := by
  filter_upwards [hd,Measure.quasiMeasurePreserving_fst.ae he] with z hz h
  change (Function.leftLim (X z.1).val _).toMeasure = _
  rw [funext h]
  exact hz

variable {Δ : Type*} [l : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous] {p : Δ → Ω}
  {d : Driver Q G a} {u : Paths.Field Ω} {v : Paths.Field Δ} {Y : Paths.Process Δ} {μ : State}

omit [IsProbabilityMeasure P] in
theorem projected_cost (mp : MeasurePreserving p Q P)
    (hξ : Measurable ξ) (hn : Measurable N) (hx : Measurable X) (hf : Measurable f)
    (hr : Paths.RepresentsLeft P (fun t w => (X w).val t) u)
    (x : Window d b γ (ξ ∘ p) (fun t z => u t (p z)))
    (y : SchemePath d b.scheme γ μ Y v)
    (hy : ∀ᵐ z ∂Q, ∀ t, (f (μ,N (p z))).val t = Y t z)
    (s : Schedule b γ T) :
    (∫⁻ w, readCost T (X w) (f (μ,N w)) ∂P) ≤ ∫⁻ w, Price s μ (ξ w) ∂P := by
  have ha : 1 ≤ a ∧ a ≤ 2 := by
    cases d with
    | white => norm_num
    | @marked δ D => exact ⟨δ.property.1.le,δ.property.2.le⟩
  have xr : Paths.RepresentsLeft Q (fun t z => (X (p z)).val t) (fun t z => u t (p z)) :=
    (mp.prod (MeasurePreserving.id (volume.restrict (Ioi (0:ℝ))))).quasiMeasurePreserving.ae hr
  have yy := window_of_path (b:=b) y
  have yr := density_congr (X:=fun z => f (μ,N (p z))) (path_equation y).2.1.leftDensity hy
  have hg := readCost_eq_gap (X:=X ∘ p) (Y:=fun z => f (μ,N (p z))) x.pred yy.pred xr yr
  have hp := zero_lt_one.trans_le ha.1
  have he := window_comparison x yy ha.1 ha.2
    ((by positivity : 0 < 1/a).le.trans (path_equation y).2.2.1)
    (path_equation y).2.2.2.le s.short s.cover
  have hp0 := mp.lintegral_comp (cost_meas hx hn hf T μ)
  have hp1 := mp.lintegral_comp ((price_meas s μ).comp hξ)
  simp only [Function.comp_def] at hp0 hp1
  rw [← hp0,← hp1]
  refine (lintegral_congr_ae (hg.mono fun _ h => h T)).le.trans (he.trans_eq ?_)
  exact (lintegral_const_mul' s.C _ (s.finite hp ha.2)).symm

omit [IsProbabilityMeasure P] in
theorem projected_noise {M : Δ → E} (mp : MeasurePreserving p Q P)
    (hn : Measurable N) (he : N ∘ p =ᵐ[Q] M) (hm : MeasurePreserving M Q ρ) :
    P.map N = ρ := by
  rw [← mp.map_eq,Measure.map_map hn mp.measurable,Measure.map_congr he,hm.map_eq]

theorem reference_cost (hf : Measurable f) {ν : State} (hn : Measurable N)
    (he : Comparison P (fun _ => ν) N (fun w => f (ν,N w)) b γ ρ f)
    (s : Schedule b γ T) (μ : State) :
    (∫⁻ a, readCost T (f (ν,a)) (f (μ,a)) ∂ρ) ≤ Price s ν μ := by
  have hm : Measurable (fun a => readCost T (f (ν,a)) (f (μ,a))) :=
    (readCost_meas _).comp ((hf.comp measurable_prodMk_left).prodMk (hf.comp measurable_prodMk_left))
  rw [← he.1,lintegral_map hm hn]
  refine (he.2 T s μ).trans_eq ?_
  simp [Price,edist_comm]

variable [StandardBorelSpace E] [Nonempty E] {J : Measure (State × E × Cad)} [IsFiniteMeasure J]

theorem diffuse_graph (b : Fixed a) (γ : ℝ) (ha : 0 < a) (ha' : a ≤ 2)
    (hf : Measurable f)
    (hn : ∀ᵐ ν ∂J.fst, (J.condKernel ν).fst = ρ)
    (hd : ∀ T, ∀ s : Schedule b γ T, ∀ ν μ,
      (∫⁻ a, readCost T (f (μ,a)) (f (ν,a)) ∂ρ) ≤ Price s μ ν)
    (hr : ∀ T, ∀ s : Schedule b γ T, ∀ μ, ∀ S : Set State, MeasurableSet S →
      (∫⁻ z in S ×ˢ univ, readCost T z.2.2 (f (μ,z.2.1)) ∂J) ≤
        ∫⁻ ν in S, Price s μ ν ∂J.fst) :
    ∀ᵐ ν ∂J.fst, J.condKernel ν = ρ.map (fun a => (a,f (ν,a))) := by
  refine conditional_graph hf hn (D:=fun n => readCost n) readCost_ext ?_
  intro n
  obtain ⟨s⟩ := schedule_exists b ha ha' γ n
  exact conditional_cost_zero (init:=s.start) hf hn (readCost_meas n) (readCost_tri n)
    (s.finite ha ha') (hr n s) (hd n s)

end Unified.Local16.Strong

#check @Unified.Local16.Strong.schedule_exists
#print axioms Unified.Local16.Strong.schedule_exists
#check @Unified.Local16.Strong.Schedule.finite
#print axioms Unified.Local16.Strong.Schedule.finite
#check @Unified.Local16.Strong.Schedule.start_meas
#print axioms Unified.Local16.Strong.Schedule.start_meas
#check @Unified.Local16.Strong.price_meas
#print axioms Unified.Local16.Strong.price_meas
#check @Unified.Local16.Strong.cost_meas
#print axioms Unified.Local16.Strong.cost_meas
#check @Unified.Local16.Strong.density_congr
#print axioms Unified.Local16.Strong.density_congr
#check @Unified.Local16.Strong.projected_cost
#print axioms Unified.Local16.Strong.projected_cost
#check @Unified.Local16.Strong.projected_noise
#print axioms Unified.Local16.Strong.projected_noise
#check @Unified.Local16.Strong.reference_cost
#print axioms Unified.Local16.Strong.reference_cost
#check @Unified.Local16.Strong.diffuse_graph
#print axioms Unified.Local16.Strong.diffuse_graph
