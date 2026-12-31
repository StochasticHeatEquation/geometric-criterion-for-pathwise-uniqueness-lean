import Unified.Laplace30.OrderFiniteActual
import Unified.Laplace30.OrderReader

/-! Only non-dual inputs remain. The correlation argument has no
Dynkin hypotheses. In particular the Gaussian sign has been supplied. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Theory12.DC30 (Tests)
set_option maxHeartbeats 500000

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω} {W : WhiteNoise P F}
    {b : Fixed α} {d : Driver P F α} {a : Admissible α γ}

def WhiteRead (W : WhiteNoise P F) (b : Fixed 2) (γ : ℝ)
    (U : State → Paths.Process Ω) (T : ℝ≥0) : Prop :=
  ∀ Y : GridFamily Ω, AllWhite W b γ Y → ∀ μ, Tests P (gridAt Y T μ) (U μ T)

theorem white_read_of_equations {b : Fixed 2} (a : Admissible 2 γ) (ht : 0 < T)
    (h : ∀ μ, ∃ v, Couple.WhiteEquation W (Couple.shifted univ b.ξ γ) μ (U μ) v) :
    WhiteRead W b γ U T := by
  intro Y hy μ
  obtain ⟨v,hv⟩ := h μ
  exact (hy.at T).probes a ht hv

def ReadSource (U : State → Paths.Process Ω) (T : ℝ≥0) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _,.white W,b,_ => WhiteRead W b γ U T
  | _,.marked N,b,a => MarkedRows N b a U T

def ForwardSource (T : ℝ≥0) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _,.white W,b,_ => WhiteLocal W b γ T
  | _,.marked N,b,a => MarkedLocal N b a T

def SignSource (T : ℝ≥0) :
    {α : ℝ} → Driver P F α → Fixed α → Admissible α γ → Prop
  | _,.white _,_,_ => True
  | _,.marked N,b,a => MarkedSign N b a T

theorem realize_grid (ht : 0 < T)
    (p : ReadSource U T d b a) (q : ForwardSource T d b a) :
    ∃ Y : GridFamily Ω, GridEvolution P b γ T Y ∧
      ∀ μ, Tests P (gridAt Y T μ) (U μ T) := by
  cases d with
  | white W =>
    obtain ⟨Y,h⟩ := all_white_exists W b a
    change WhiteLocal W b γ T at q
    exact ⟨Y,(h.at T).evolution a ht (q.dynkin a ht),p Y h⟩
  | @marked δ N =>
    obtain ⟨Y,h⟩ := marked_grids_exist N b a
    change MarkedLocal N b a T at q
    exact ⟨Y,h.evolution q.dynkin,h.probes ht p⟩

theorem continuous_from_sources (ht : 0 < T) (p : ReadSource U T d b a)
    (s : SignSource T d b a) (μ ν : State) :
    ContinuousCorrelation P T ν (U (μ+ν)) (U μ) := by
  cases d with
  | white W =>
    obtain ⟨Y,h⟩ := all_white_exists W b a
    exact h.continuous a ht (p Y h) μ ν
  | @marked δ N =>
    obtain ⟨Y,h⟩ := marked_grids_exist N b a
    exact h.continuous ht (h.probes ht p) s μ ν

theorem Physical.laplace_actual (h : Physical d b γ U)
    (a : Admissible α γ) (ht : 0 < T) (p : ReadSource U T d b a)
    (q : ForwardSource T d b a) (s : SignSource T d b a) :
    (∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∃ B, ∀ x, f x ≤ B) →
      UniformDecay {f} → Set.Finite {x | ¬ ContinuousAt f x} →
      StartConvex (value (laws P U T) f) ∧ Multiplies (value (laws P U T) f)) ∧
    ∀ μ ν : State, BorelCorrelation P T ν (U (μ+ν)) (U μ) := by
  obtain ⟨Y,e,r⟩ := realize_grid ht p q
  exact laplace_order_proof a ht h (e.pass r) (e.compare a ht (all_dual b a T))
    (continuous_from_sources ht p s)

theorem Physical.product_actual (h : Physical d b γ U)
    (a : Admissible α γ) (ht : 0 < T) (p : ReadSource U T d b a)
    (q : ForwardSource T d b a) {f : ℝ → ℝ} {L : ℝ} (cf : Continuous f)
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ L) :
    Multiplies (value (laws P U T) f) := by
  obtain ⟨Y,e,r⟩ := realize_grid ht p q
  exact h.product_dynamics a ht e (all_dual b a T) r cf hf hb

/-- Change both versions on the original common driver, with no simultaneous
exceptional set over uncountably many starts. -/
theorem Physical.versions (h : Physical d b γ U) {μ ν : State}
    {X Y : Paths.Process Ω} {v w : Paths.Field Ω}
    (hx : Local16.SchemePath d b.scheme γ (μ+ν) X v)
    (hy : Local16.SchemePath d b.scheme γ μ Y w)
    (c : ContinuousCorrelation P T ν (U (μ+ν)) (U μ)) :
    ContinuousCorrelation P T ν X Y := by
  obtain ⟨i,hi⟩ := h (μ+ν)
  obtain ⟨j,hj⟩ := h μ
  have ex := Local16.Strong.pathwise_unique (d:=d) (b:=b) hx hi
  have ey := Local16.Strong.pathwise_unique (d:=d) (b:=b) hy hj
  intro g hg ψ hp hd
  have e₀ : (∫ ω, ψ (Y T ω) ∂P) = ∫ ω, ψ (U μ T ω) ∂P :=
    integral_congr_ae (ey.mono fun _ e => congrArg ψ (e.1 T))
  have e₁ : (∫ ω, (obs g (X T ω) - obs g (Y T ω)) * ψ (Y T ω) ∂P) =
      ∫ ω, (obs g (U (μ+ν) T ω) - obs g (U μ T ω)) * ψ (U μ T ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [ex,ey] with ω a₀ b₀
    rw [a₀.1 T,b₀.1 T]
  rw [e₀,e₁]
  exact c g hg ψ hp hd

def PairSources (a : Admissible α γ) : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : Driver P F α} {b : Fixed α} {U : State → Paths.Process Ω},
    Physical d b γ U → ∀ T : ℝ≥0, 0 < T → ReadSource U T d b a ∧ SignSource T d b a

theorem continuous_pairs_actual (a : Admissible α γ) (p : PairSources.{u} a) :
    ContinuousPairs.{u} α γ := by
  intro Ω m P ip F iF jF d b μ ν X Y v w hx hy T ht
  obtain ⟨U,h⟩ := physical_exists d b a
  obtain ⟨r,s⟩ := p h T ht
  exact h.versions hx hy (continuous_from_sources ht r s μ ν)

end Unified.Laplace30.DualOrder
