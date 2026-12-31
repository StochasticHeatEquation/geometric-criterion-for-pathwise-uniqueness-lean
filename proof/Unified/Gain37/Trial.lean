import Unified.Gain37.Along

/-! Read the same selected pairs in the L50 convention. In particular, the
return rate is read on a genuine solution from δ₀ and the terminal law is
a realized kernel for the actual input on each individual probability space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17 Local17.Physical
open DotTakeover.LocalizedAncestor (ReturnAt Laws terminalTest upperLoss TerminalLoss GridLoss
  fixed_grid PointwiseAncestors atCenter scale)
open DotTakeover.LocalizedAncestor.Many (oldAt old_eq liftPair scale_eq)
open DotTakeover.SampleUpper (ordinaryRealizedKernel ordinary_realized_kernel)
open CriticalGeometry (returnTest continuousReturn)
open CriticalGeometry.DF5 (PhysicalRate point point_ne)
universe u v
variable {α γ ρ : ℝ} {p : ℕ → ManyLog.Pair.{0} α γ}
set_option maxHeartbeats 1500000

theorem kernel_zero (μ : FiniteMeasure ℝ) (h : ℝ) :
    HeatStart.evolve μ h 0 = Physical.moment μ h := by
  simp only [HeatStart.evolve,Physical.moment,zero_sub,heatKernel_neg]

theorem on_point {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {X : Paths.Process Ω}
    {x : Paths.Field Ω} {K : Law} {c C h₀ : ℝ}
    (px : Paths.PathData P F α point X x) (law : ∀ t, P.map (X t) = K t point)
    (hc : 0 < c) (hh : 0 < h₀)
    (bounds : ∀ h ∈ Ioc (0:ℝ) h₀,
      let q := ∫ μ : FiniteMeasure ℝ, returnTest (h^(-powerIndex α γ) * Physical.moment μ h)
        ∂K (1-h).toNNReal point
      c*h^ρ ≤ q ∧ q ≤ C*h^ρ) : PhysicalRate P X (powerIndex α γ) ρ := by
  refine ⟨c,C,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)]
    with h hp hu
  have hh' : 0 < h := hp
  have b := bounds h ⟨hh',le_of_lt hu⟩
  have mx : Measurable (X (1-h).toNNReal) := (px.adapted _).mono (F.le _) le_rfl
  simp only [← kernel_zero] at b
  rw [← law, integral_map mx.aemeasurable
    (continuousReturn hh' (powerIndex α γ)).2.aestronglyMeasurable] at b
  exact b

theorem physical_return (r : ManyLog.Return.{v} α γ ρ) : ReturnAt.{v} α γ ρ := by
  obtain ⟨K,k,c,C,h₀,hc,_,hh,_,bound⟩ := r
  rcases k with ⟨hg,rfl,rfl,exist⟩ | ⟨a,hg,rfl,rfl,exist⟩
  · obtain ⟨S,m,Q,pr,G,hr,hs,W,X,u,sol⟩ := exist point point_ne
    have law := Shift.white_from_state (Shift.white_start_iff.mp sol).2
    exact ⟨S,m,Q,pr,G,hr,hs,X,u,.inl ⟨rfl,W,sol⟩,on_point sol.paths law hc hh bound⟩
  · obtain ⟨S,m,Q,pr,G,hr,hs,N,X,u,sol⟩ := exist point point_ne
    have law := Shift.jump_from_state (Shift.jump_start_iff.mp sol).2
    exact ⟨S,m,Q,pr,G,hr,hs,X,u,.inr ⟨a,rfl,N,sol⟩,on_point sol.paths law hc hh bound⟩

def sample_data (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ) {K : ℕ → ℝ}
    (hp : ManyLog.Sampling d p K) :
    DotTakeover.LocalizedAncestor.Sampling.{v,0} (fun n => liftPair (p n)) where
  adm := d.admissible
  ρ := d.ρ
  σ := d.σ
  b := d.b
  rate := physical_return r
  rho := ⟨d.rho_pos,d.rho_lt⟩
  index := d.subcritical
  sigma := ⟨d.sigma_pos,d.sigma_lt⟩
  gap := d.sigma_k
  bpos := d.b_pos
  bLow := d.room₁
  bHigh := d.room₂
  Cstar := d.C
  G := d.G
  K := K
  Cpos := d.C_pos
  Gpos := d.G_pos
  increasing := hp.increasing
  diverges := hp.diverges
  small := hp.mass
  starts := by
    intro n
    have h := (hp.boxes n).1
    simpa only [heat,zero_sub,heatKernel_neg] using h
  moment := fun n => (hp.boxes n).2
  entropy := hp.low
  exhaust := ⟨hp.offset,fun R _ => hp.exhausts R⟩

theorem price_terminal (N : ℕ) (k y : ℝ) :
    terminalTest N k y = price y (Real.sqrt (h N)) ((h N)^(k+1/2)) := by
  funext x
  rw [DotTakeover.LocalizedAncestor.terminal_literal,scale_eq]
  by_cases hx : x ∈ Metric.ball y (Real.sqrt (h N))
  · rw [indicator_of_mem hx,price,indicator_of_mem hx,one_div]
  rw [indicator_of_notMem hx,price,indicator_of_notMem hx,zero_div]

theorem terminal_rates (d : Data α γ) (K : Laws)
    (law : DotTakeover.LocalizedAncestor.Ordinary (fun n => liftPair (p n)) K)
    (term : ∀ N, Terminals (lead d.admissible) N p) :
    TerminalLoss (fun n => liftPair (p n)) K (lead d.admissible) := by
  obtain ⟨_,_,_,_,tab⟩ := options d
  obtain ⟨W,_,_,eq,_⟩ := tab 0
  rw [← eq] at term ⊢
  intro N i hi
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
  apply capture (p:=p) (R:=fun n => upperLoss K (powerIndex α γ) W.lap N i n)
  intro ε hε
  filter_upwards [term N ε hε] with n hn y hy
  rw [price_terminal,scale_eq]
  exact short_error (w:=W) (p:=p n) (K:=K n) (v:=h i) (r:=Real.sqrt (h N))
    (z:=(h N)^exponentA α γ) (y:=y) (fee:=ε*(p n).m) (law n) (hn i lo up y hy)

def ordinary_laws (d : Data α γ) (p : ℕ → Pair.{0} α γ) : Laws :=
  fun n => ordinaryRealizedKernel d.admissible (p n).input (p n).coef

theorem realized (d : Data α γ) :
    DotTakeover.LocalizedAncestor.Ordinary (fun n => liftPair (p n)) (ordinary_laws d p) :=
  fun _ => ordinary_realized_kernel _ _ _

theorem grid_rates (d : Data α γ) (term : ∀ N, Terminals (lead d.admissible) N p) :
    GridLoss (fun n => liftPair (p n)) (ordinary_laws d p) (lead d.admissible) :=
  fixed_grid (realized d) (terminal_rates d _ (realized d) term)

theorem pointwise_bridge (a : PointwiseAncestors (fun n => liftPair (p n))) :
    ∀ t ∈ Icc (5/4:ℝ) (3/2), ∀ y : ℝ, |y| ≤ 1 → AtCenter p t y := by
  intro t ht y hy
  obtain ⟨L,B,c,hL,hB,hc,go⟩ := a t ht y hy
  refine ⟨L,B,c,hL,hB,hc,?_⟩
  filter_upwards [go] with N hN
  obtain ⟨e,_,lim,low⟩ := hN
  exact ⟨e,lim,by simpa only [old_eq] using low⟩

end Unified.Gain37
