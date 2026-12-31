import Unified.Laplace30.OrderRecords

/-! Two starts, one common noise record. The result specifies their joint
terminal distribution, including the dependence between the coordinates. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.DualOrder
open Local16.Strong (Fixed Reader)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (whiteRecord)
open Group17.StableArray (fullArray)
universe u
set_option maxHeartbeats 580000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type u} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {U : State → Paths.Process Ω} {V : State → Paths.Process Λ}
    {d : Driver P F α} {e : Driver Q G α} {b : Fixed α}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem white_case (d : Driver P F α) (h : α = 2) :
    ∃ W : WhiteNoise P F, (h ▸ d : Driver P F 2) = .white W := by
  cases d with
  | white W => exact ⟨W,rfl⟩
  | @marked δ N => exact (δ.property.2.ne h).elim

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem marked_case (δ : Stable.Index) (d : Driver P F α) (h : α = δ.val) :
    ∃ N : Stable.MarkedPRM δ P F, (h ▸ d : Driver P F δ.val) = .marked N := by
  cases d with
  | white W => exact (δ.property.2.ne h.symm).elim
  | @marked ε N =>
    have he : ε = δ := Subtype.ext h
    subst ε
    exact ⟨N,rfl⟩

theorem common_records (d : Driver P F α) (e : Driver Q G α) (b : Fixed α)
    (ok : Admissible α γ) :
    ∃ (A : Type) (_ : MeasurableSpace A) (ρ : Measure A) (f : Reader A)
      (a : Ω → A) (c : Λ → A), Measurable f ∧ MeasurePreserving a P ρ ∧
        MeasurePreserving c Q ρ ∧ Physical d b γ (onRecord f a) ∧ Physical e b γ (onRecord f c) := by
  cases d with
  | white W =>
    obtain ⟨V,he⟩ := white_case e rfl
    change e = Driver.white V at he
    subst e
    obtain ⟨ρ,_,_,_,f,hf,_,all⟩ := Local16.Strong.white_on_every_input.{u} b ok
    exact ⟨_,_,ρ,f,whiteRecord W,whiteRecord V,hf.measurable,(all W).1,(all V).1,
      fun μ => ⟨leftDensity _,((all W).2 μ).1⟩,fun μ => ⟨leftDensity _,((all V).2 μ).1⟩⟩
  | @marked δ N =>
    obtain ⟨M,he⟩ := marked_case δ e rfl
    change e = Driver.marked M at he
    subst e
    obtain ⟨ρ,_,_,_,f,hf,_,all⟩ := Local16.Strong.marked_on_every_input.{u} δ b ok
    exact ⟨_,_,ρ,f,fullArray N .all,fullArray M .all,hf.measurable,(all N).1,(all M).1,
      fun μ => ⟨leftDensity _,((all N).2 μ).1⟩,fun μ => ⟨leftDensity _,((all M).2 μ).1⟩⟩

def pairLaw (P : Measure Ω) (U : State → Paths.Process Ω) (T : ℝ≥0) (μ ν : State) :=
  P.map (fun ω => (U μ T ω,U ν T ω))

theorem Physical.pair_ae (h : Physical d b γ U) {Z : State → Paths.Process Ω}
    (z : Physical d b γ Z) (T : ℝ≥0) (μ ν : State) :
    pairLaw P U T μ ν = pairLaw P Z T μ ν := by
  apply Measure.map_congr
  obtain ⟨u,hu⟩ := h μ
  obtain ⟨v,hv⟩ := h ν
  obtain ⟨x,hx⟩ := z μ
  obtain ⟨y,hy⟩ := z ν
  filter_upwards [Local16.Strong.pathwise_unique (d:=d) (b:=b) hu hx,
    Local16.Strong.pathwise_unique (d:=d) (b:=b) hv hy] with ω h₁ h₂
  exact Prod.ext (h₁.1 T) (h₂.1 T)

theorem Physical.pair_law (h : Physical d b γ U) (k : Physical e b γ V)
    (ok : Admissible α γ) (T : ℝ≥0) (μ ν : State) :
    pairLaw P U T μ ν = pairLaw Q V T μ ν := by
  obtain ⟨A,mA,ρ,f,a,c,hf,ha,hc,p,q⟩ := common_records d e b ok
  let _ := mA
  rw [h.pair_ae p,k.pair_ae q]
  have ms := (record_meas hf μ T).prodMk (record_meas hf ν T)
  have e₀ := congrArg (Measure.map (fun i => ((f (μ,i)).val T,(f (ν,i)).val T)))
    (ha.map_eq.trans hc.map_eq.symm)
  rw [Measure.map_map ms ha.measurable,Measure.map_map ms hc.measurable] at e₀
  exact e₀

theorem Physical.pair_meas (h : Physical d b γ U) (T : ℝ≥0) (μ ν : State) :
    Measurable (fun ω => (U μ T ω,U ν T ω)) :=
  ((h.adapted μ T).mono (F.le T) le_rfl).prodMk ((h.adapted ν T).mono (F.le T) le_rfl)

theorem Physical.cross_law (h : Physical d b γ U) (k : Physical e b γ V)
    (ok : Admissible α γ) (T : ℝ≥0) : laws P U T = laws Q V T := by
  funext μ
  have eq := congrArg (Measure.map Prod.fst) (h.pair_law k ok T μ μ)
  unfold pairLaw at eq
  rw [Measure.map_map measurable_fst (h.pair_meas T μ μ),
    Measure.map_map measurable_fst (k.pair_meas T μ μ)] at eq
  exact eq

theorem Physical.pair_integral (h : Physical d b γ U) (k : Physical e b γ V)
    (ok : Admissible α γ) (T : ℝ≥0) (μ ν : State) (f : State × State → ℝ)
    (mf : Measurable f) :
    (∫ ω, f (U μ T ω,U ν T ω) ∂P) = ∫ ω, f (V μ T ω,V ν T ω) ∂Q := by
  have eq := congrArg (fun ρ => ∫ x, f x ∂ρ) (h.pair_law k ok T μ ν)
  dsimp only [pairLaw] at eq
  rwa [integral_map (h.pair_meas T μ ν).aemeasurable mf.aestronglyMeasurable,
    integral_map (k.pair_meas T μ ν).aemeasurable mf.aestronglyMeasurable] at eq

attribute [local instance] Theory15.stateBorel

theorem Physical.transfer (h : Physical d b γ U) (k : Physical e b γ V)
    (ok : Admissible α γ) (T : ℝ≥0) {μ ν : State}
    (c : ContinuousCorrelation P T ν (U (μ+ν)) (U μ)) :
    ContinuousCorrelation Q T ν (V (μ+ν)) (V μ) := by
  intro g hg ψ hψ hd
  have ht : Test g ‖g‖ := ⟨g.continuous.measurable,hg,
    fun x => (le_abs_self _).trans (g.norm_coe_le_norm x)⟩
  have mp : Measurable (fun z : State × State => ψ z.2) := ψ.continuous.measurable.comp measurable_snd
  have e₁ := h.pair_integral k ok T (μ+ν) μ
    (fun z => (obs g z.1 - obs g z.2) * ψ z.2)
    (((ht.obs_meas.comp measurable_fst).sub (ht.obs_meas.comp measurable_snd)).mul mp)
  have e₂ := h.pair_integral k ok T (μ+ν) μ (fun z => ψ z.2) mp
  exact e₁.symm.trans_le ((c g hg ψ hψ hd).trans_eq (congrArg (heatValue T ν g * ·) e₂))

end Unified.Laplace30.DualOrder
