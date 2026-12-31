import L07Terminal
import K3Transition
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem CriticalGeometry
open Unified Unified.Local16 DotIntegrals.Regularization
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal
namespace SHEUnified.K3.Physical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] Run.m Run.prob Run.complete Run.right
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u
variable {a γ b : ℝ} {μ : State} {c : Scheme a}

def Run.family (w : Run.{u} a γ b μ c) : Family.{u} 1 :=
  ⟨⟨w.Ω,w.P,w.F⟩, fun _ => w.X,fun _ => w.ufield⟩

theorem extract_white {c : Scheme 2} (w : Run.{u} 2 γ b μ c) :
    ∃ W : WhiteNoise w.P w.F, ClockRoot.WhiteEquation W c γ μ w.X w.ufield := by
  suffices ∀ {a : ℝ} {c : Scheme a} (w : Run.{u} a γ b μ c) (e : a = 2),
      ∃ W : WhiteNoise w.P w.F, ClockRoot.WhiteEquation W (e ▸ c) γ μ w.X w.ufield from
    this w rfl
  rintro a c @⟨Ω,m,P,prob,F,complete,right,D,X,u,h⟩ e
  cases D with
  | white W => exact ⟨W,h.data,h.equation⟩
  | @marked α N => exact (α.property.2.ne e).elim

theorem extract_jump {α : Stable.Index} {c : Scheme α.val} (w : Run.{u} α.val γ b μ c) :
    ∃ D : Stable.MarkedPRM α w.P w.F, ClockRoot.MarkedEquation D c γ μ w.X w.ufield := by
  suffices ∀ {a : ℝ} {c : Scheme a} (w : Run.{u} a γ b μ c) (e : a = α.val),
      ∃ N : Stable.MarkedPRM α w.P w.F, ClockRoot.MarkedEquation N (e ▸ c) γ μ w.X w.ufield from
    this w rfl
  rintro a c @⟨Ω,m,P,prob,F,complete,right,D,X,u,h⟩ e
  cases D with
  | white W => exact (α.property.2.ne e.symm).elim
  | @marked β N =>
    have ee : β = α := Subtype.ext e
    subst β
    exact ⟨N,h.data,h.equation⟩
#check @TendstoInDistribution.tendsto
#print axioms extract_white
#print axioms extract_jump

theorem law_norm {m : State} {s : Scheme a} (w : Run.{u} a γ b m s) :
    (w.P.map (w.X (1-b).toNNReal)).toProbabilityMeasure = w.law := by
  change (w.law : Measure State).toProbabilityMeasure = w.law
  simp

theorem terminal_limit (ok : RootAux.Admissible a γ) (hb : b ∈ Ioo (0:ℝ) 1)
    (w : ℕ → RegularRun.{u} a γ b)
    (hz : Tendsto (fun n => (w n).ξ) atTop (𝓝 0))
    (he : ∀ l d : ℝ, ∀ᶠ n in atTop, Icc l d ⊆ (w n).A)
    (x : State) (hx : Tendsto (fun n => (w n).start) atTop (𝓝 x)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (z : Run.{u} a γ b x .power),
      Tendsto (fun n => (w (φ n)).law) atTop (𝓝 z.law) := by
  let c (n : ℕ) : Scheme a := .regularized (w n).ξ (w n).pos (w n).A
    (w n).interval (w n).bounded (w n).full
  have reg : (config ok).Regime c .power :=
    .exhausting _ (fun n => (w n).pos) _ (fun n => (w n).interval)
      (fun n => (w n).bounded) (fun n => (w n).full) hz (fun R _ => he (-R) R)
  have init : ∀ _ : Fin 1, Tendsto (fun n => (w n).start) atTop (𝓝 x) := fun _ => hx
  rcases ok.upper.eq_or_lt with h|h
  · subst a
    choose W hw using fun n => extract_white (w n).run
    obtain ⟨φ,S,B,v,Z,hφ,heq,ht⟩ := L07_terminal_white
      (r:=fun n => (w n).run.family) (ν:=fun n _ => (w n).start) (μ:=fun _ => x)
      ok reg init W (fun n _ => hw n) 0 hb.2
    let z : Run.{u} 2 γ b x .power := ⟨S.Ω,S.P,S.ℱ,.white B,Z 0,v 0,
      ⟨⟨ok.power,ok.sub⟩,(heq 0).choose,(heq 0).choose_spec⟩⟩
    refine ⟨φ,hφ,z,?_⟩
    simp_rw [RegularRun.law,← law_norm]
    exact ht.tendsto
  · let α : Stable.Index := ⟨a,ok.lower,h⟩
    choose W hw using fun n => extract_jump (α:=α) (w n).run
    obtain ⟨φ,S,B,v,Z,hφ,heq,ht⟩ := L07_terminal_jump (α:=α)
      (r:=fun n => (w n).run.family) (ν:=fun n _ => (w n).start) (μ:=fun _ => x)
      ok reg init W (fun n _ => hw n) 0 hb.2
    let z : Run.{u} a γ b x .power := ⟨S.Ω,S.P,S.ℱ,.marked B,Z 0,v 0,
      ⟨⟨ok.power,ok.sub⟩,(heq 0).choose,(heq 0).choose_spec⟩⟩
    refine ⟨φ,hφ,z,?_⟩
    simp_rw [RegularRun.law,← law_norm]
    exact ht.tendsto

theorem compact_from_L11 (ok : RootAux.Admissible a γ) {L M ε r k : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (hm : 0 < M) (hl : 0 < L)
    (power : State → ProbabilityMeasure State)
    (identify : ∀ x ∈ box (2*L), ∀ z : Run.{u} a γ b x .power,
      Full z.D γ x z.X z.ufield → z.law = power x)
    (lower : ∀ x ∈ box (2*L), ENNReal.ofReal (8 * b ^ r) ≤
      (power x : Measure State) {ν | zoomState ν b k 0 ∈ target L ε})
 :
    ∃ ξ > (0:ℝ), ∃ R > (0:ℝ), ∀ w : RegularRun.{u} a γ b, w.ξ ≤ ξ →
      Icc (-R) R ⊆ w.A → w.start ∈ starts L M →
      ENNReal.ofReal (6 * b ^ r) ≤
        w.run.P {ω | zoomState (w.run.X (1-b).toNNReal ω) b k 0 ∈ target L ε} := by

  refine compact_entry_actual hb hm hl power identify lower ?_
  intro w _ hz he x _ hx
  exact terminal_limit ok hb w hz he x hx

local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

theorem compact_original (ok : RootAux.Admissible a γ) {L ε r : ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (hl : 0 < L) (_hr : 0 < r) (_he : 0 < ε)
    (lower : ∀ x ∈ box (2*L), ∀ z : Run.{u} a γ b x .power,
      Full z.D γ x z.X z.ufield →
      ENNReal.ofReal (8 * b ^ r) ≤
        z.P {ω | zoomState (z.X (1-b).toNNReal ω) b ((3-a)/(2*(a-a*γ))) 0 ∈ target L ε}) :
    ∀ M : ℝ, 0 < M → ∃ ξ > (0:ℝ), ∃ R > (0:ℝ), ∀ w : RegularRun.{u} a γ b, w.ξ ≤ ξ →
      Icc (-R) R ⊆ w.A → w.start ∈ starts L M →
      ENNReal.ofReal (6 * b ^ r) ≤
        w.run.P {ω | zoomState (w.run.X (1-b).toNNReal ω) b ((3-a)/(2*(a-a*γ))) 0 ∈ target L ε} := by
  intro M hm
  let k := (3-a)/(2*(a-a*γ))
  let O := {ν : State | zoomState ν b k 0 ∈ target L ε}
  have op : IsOpen O := event_open hb.1 k L ε
  have law (x : State) (c : Scheme a) (z : Run.{u} a γ b x c) :
      (z.law : Measure State) O =
        z.P {ω | zoomState (z.X (1-b).toNNReal ω) b k 0 ∈ target L ε} :=
    Measure.map_apply z.meas op.measurableSet
  by_contra! bad
  let rad : ℕ → ℝ := fun n => n + (1:ℝ)
  have rp (n) : 0 < rad n := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  choose w hw ha hk small using fun n => bad _ (inv_pos.mpr (rp n)) _ (rp n)
  obtain ⟨x,hx,φ,hφ,tx⟩ := (starts_compact L hm).isSeqCompact
    (x:=fun n => (w n).start) hk
  have tr : Tendsto rad atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ rad n from le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have t := tr.comp hφ.tendsto_atTop
  have hz : Tendsto (fun n => (w (φ n)).ξ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_inv_atTop_zero.comp t)
      (fun n => (w (φ n)).pos.le) (fun n => hw _)
  have he (l d : ℝ) : ∀ᶠ n in atTop, Icc l d ⊆ (w (φ n)).A := by
    filter_upwards [t.eventually (eventually_ge_atTop (-l)),t.eventually (eventually_ge_atTop d)]
      with n hn hn'
    exact (Icc_subset_Icc (neg_le.mp hn) hn').trans (ha _)
  obtain ⟨ψ,_,z,tz⟩ := terminal_limit ok hb (w ∘ φ) hz he x tx
  have lo := lower x hx.1 z (power_solution hl hx.1 z)
  have port := ProbabilityMeasure.le_liminf_measure_open_of_tendsto tz op
  rw [law] at port
  apply (SHEUnified.K3.Entry.entry_gap hb.1 r).not_ge
  refine lo.trans (port.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)))
  exact (law _ _ (w (φ (ψ n))).run).le.trans (small _).le

#print axioms terminal_limit
#print axioms compact_from_L11
#print axioms compact_original
#check @compact_from_L11
#check @compact_original
end SHEUnified.K3.Physical