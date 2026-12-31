import Group12Main.TerminalJoint
import DotRegularizationLimit

/- The limit only needs a single physical component at one time.
   For any sequence of actual regularized equations the original
   power kernel identifies every extracted subsequential law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Local16
open DotIntegrals.Regularization G23.Fields G23.Coefficient
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal
open Unified.Local17.Physical
namespace SHEUnified.L14Term
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
attribute [local instance] ambient_polish ambientMeas ambientBorel
variable {m : ℕ} {i : Option Stable.Index} {γ : ℝ}
    {r : ℕ → Family.{0} m} {ν : ℕ → Fin m → FM} {μ : Fin m → FM}


def terminalDist (r : Family.{0} m) (k : Fin m) : ProbabilityMeasure FM := by
  classical
  exact if h : IsProbabilityMeasure (r.S.P.map (r.Y k 1))
    then ⟨r.S.P.map (r.Y k 1),h⟩ else ⟨Measure.dirac 0,inferInstance⟩

theorem dist_eq (R : Family.{0} m) (k : Fin m)
    (h : Measurable (R.Y k 1)) : (terminalDist R k).toMeasure = R.S.P.map (R.Y k 1) := by
  have hp := (Measure.isProbabilityMeasure_map_iff h.aemeasurable (μ:=R.S.P)).mpr R.S.prob
  simp [terminalDist,hp]

theorem mapped_limit {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {Λ : Type} [MeasurableSpace Λ] {Pn : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {P : Measure Λ} [IsProbabilityMeasure P]
    {X : ∀ n, Ω n → FM} {Y : Λ → FM} {p : ℕ → ProbabilityMeasure FM} {q : ProbabilityMeasure FM}
    (h : TendstoInDistribution X atTop Y Pn P)
    (he : ∀ n, (p n).toMeasure = (Pn n).map (X n)) (hq : q.toMeasure = P.map Y) :
    Tendsto p atTop (𝓝 q) := by
  have l := h.tendsto
  have eg : q = (P.map Y).toProbabilityMeasure := ProbabilityMeasure.toMeasure_injective hq
  rw [eg]
  refine l.congr ?_
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  exact (he n).symm

theorem white_limit (hg : 1 / (2:ℝ) ≤ γ ∧ γ < 1)
    {c : ℕ → Scheme 2} (reg : (config (γ := γ)
      (show RootAux.Admissible 2 γ from ⟨by norm_num,le_rfl,hg.1,hg.2⟩)).Regime c .power)
    (init : ∀ k, Tendsto (fun n => ν n k) atTop (𝓝 (μ k)))
    (W : ∀ n, WhiteNoise (r n).S.P (r n).S.ℱ)
    (eq : ∀ n k, ClockRoot.WhiteEquation (W n) (c n) γ (ν n k) ((r n).Y k) ((r n).v k))
    (k : Fin m) (nz : μ k ≠ 0) :
    Tendsto (fun n => terminalDist (r n) k) atTop (𝓝 (Group12.Terminal.marginal (i:=none) hg (μ k))) := by
  let ok : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,hg.1,hg.2⟩
  apply tendsto_of_subseq_tendsto
  intro ψ hp
  obtain ⟨χ,_,mono⟩ := strictMono_subseq_of_tendsto_atTop hp
  obtain ⟨φ,S,B,v,Z,_,hz,_,slices⟩ :=
    (regularization_limit_white (r:=r) ok reg init W eq).2 (ψ ∘ χ) mono
  obtain ⟨data,tests⟩ := hz k
  have weak : orderedWeak none γ S.P S.ℱ (μ k) (Z k) :=
    ⟨B,v k,white_power_path ⟨hg,data,tests⟩⟩
  have law := (ordered_weak_law (i := none) hg nz weak 1).2
  have d := slices 1 (fun _ => k) (fun _ => 1) (fun _ => zero_lt_one)
  have l := d.continuous_comp (g := fun z : Ambient m × (Fin 1 → FM) => z.2 0)
    ((continuous_apply _).comp continuous_snd)
  refine ⟨χ ∘ φ,mapped_limit l (fun n => ?_) law.symm⟩
  let j := ψ (χ (φ n))
  obtain ⟨ha,_⟩ := eq j k
  exact dist_eq (r j) k ((ha.adapted 1).mono ((r j).S.ℱ.le 1) le_rfl)

theorem jump_limit {e : Stable.Index} (hg : 1 / e.val ≤ γ ∧ γ < 1)
    {c : ℕ → Scheme e.val} (reg : (config (γ := γ)
      (show RootAux.Admissible e.val γ from ⟨e.property.1,e.property.2.le,hg.1,hg.2⟩)).Regime c .power)
    (init : ∀ k, Tendsto (fun n => ν n k) atTop (𝓝 (μ k)))
    (W : ∀ n, Stable.MarkedPRM e (r n).S.P (r n).S.ℱ)
    (eq : ∀ n k, ClockRoot.MarkedEquation (W n) (c n) γ (ν n k) ((r n).Y k) ((r n).v k))
    (k : Fin m) (nz : μ k ≠ 0) :
    Tendsto (fun n => terminalDist (r n) k) atTop (𝓝 (Group12.Terminal.marginal (i:=some e) hg (μ k))) := by
  let ok : RootAux.Admissible e.val γ := ⟨e.property.1,e.property.2.le,hg.1,hg.2⟩
  apply tendsto_of_subseq_tendsto
  intro ψ hp
  obtain ⟨χ,_,mono⟩ := strictMono_subseq_of_tendsto_atTop hp
  obtain ⟨φ,S,B,v,Z,_,hz,_,slices⟩ :=
    (regularization_limit_jump (r:=r) (α:=e) ok reg init W eq).2 (ψ ∘ χ) mono
  obtain ⟨data,tests⟩ := hz k
  have weak : orderedWeak (some e) γ S.P S.ℱ (μ k) (Z k) :=
    ⟨B,v k,marked_power_path ⟨hg,data,tests⟩⟩
  have law := (ordered_weak_law (i := some e) hg nz weak 1).2
  have d := slices 1 (fun _ => k) (fun _ => 1) (fun _ => zero_lt_one)
  have l := d.continuous_comp (g := fun z : Ambient m × (Fin 1 → FM) => z.2 0)
    ((continuous_apply _).comp continuous_snd)
  refine ⟨χ ∘ φ,mapped_limit l (fun n => ?_) law.symm⟩
  let j := ψ (χ (φ n))
  obtain ⟨ha,_⟩ := eq j k
  exact dist_eq (r j) k ((ha.adapted 1).mono ((r j).S.ℱ.le 1) le_rfl)

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.white_limit
#print axioms SHEUnified.L14Term.jump_limit
