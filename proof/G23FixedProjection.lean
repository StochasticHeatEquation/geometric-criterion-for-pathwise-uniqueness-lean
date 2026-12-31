import G23FixedLaws
import Unified.DotTakeover.RegDensity
import N2StableMarginal
import N3GaussianMarginal
import N6NaturalArray
import Actual.Subsequence

/-! Single-component fixed scheme. A raw observation contains only the
local density class and the full array. It has no time-slice coordinates. -/
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Local16 SheTheorem TopologicalSpace
open G23.JointLaw Group17.StableArray
open SHEClosed.Actual.Tight hiding State
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace G23.FixedProjection
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 800000

open Group17.Noise
abbrev Density := SHEClosed.Actual.PathSpace.Space
abbrev Raw (D : Type) := Density × D

structure Run (D : Type) [MeasurableSpace D] where
  S : G23.JointLaw.Space.{u}
  X : Paths.Process S.Ω
  u : Paths.Field S.Ω
  A : S.Ω → D
  meas : Measurable A

variable {D : Type} [MeasurableSpace D] {γ a : ℝ}

def Run.field (r : Run D) := SHEClosed.Actual.PathSpace.path r.u
def Run.raw (r : Run D) (ω : r.S.Ω) : Raw D := (r.field ω,r.A ω)
def Run.joint (r : Run D) (μ : State) := law r.S.P μ r.X r.A
def Run.input (r : Run D) (b : Regular a) (γ : ℝ) (μ : State) : Prop :=
  ∃ d : ClockRoot.Driver r.S.P r.S.ℱ a, SchemePath d b.val γ μ r.X r.u

def White (b : Regular 2) (γ : ℝ) (μ : State) (r : Run WhiteData) : Prop :=
  RootAux.Admissible 2 γ ∧ ∃ W : WhiteNoise r.S.P r.S.ℱ,
    ClockRoot.WhiteEquation W b.val γ μ r.X r.u ∧ r.A = whiteRecord W

def Marked (α : Stable.Index) (b : Regular α.val) (γ : ℝ) (μ : State)
    (r : Run MarkedData) : Prop :=
  RootAux.Admissible α.val γ ∧ ∃ N : Stable.MarkedPRM α r.S.P r.S.ℱ,
    ClockRoot.MarkedEquation N b.val γ μ r.X r.u ∧ r.A = fullArray N .all

theorem white_input {μ : State} {r : Run WhiteData} {b : Regular 2} (h : White b γ μ r) :
    r.input b γ μ := by
  obtain ⟨ha,W,hX,_⟩ := h
  refine ⟨.white W,?_⟩
  change Series.WhitePath W b.val γ μ r.X r.u
  exact ⟨⟨ha.power,ha.sub⟩,hX.choose,hX.choose_spec⟩

theorem marked_input {α : Stable.Index} {μ : State} {r : Run MarkedData} {b : Regular α.val}
    (h : Marked α b γ μ r) : r.input b γ μ := by
  obtain ⟨ha,N,hX,_⟩ := h
  refine ⟨.marked N,?_⟩
  change Series.MarkedPath N b.val γ μ r.X r.u
  exact ⟨⟨ha.power,ha.sub⟩,hX.choose,hX.choose_spec⟩

theorem white_iff {b : Regular 2} {μ : State} {Q : ProbabilityMeasure (Joint WhiteData)} :
    WhiteLaw.{u} b γ μ Q ↔ ∃ r : Run.{u} WhiteData, White b γ μ r ∧ Q = r.joint μ := by
  constructor
  · rintro ⟨ha,S,W,X,v,h,rfl⟩
    exact ⟨⟨S,X,v,whiteRecord W,white_meas W⟩,⟨ha,W,h,rfl⟩,rfl⟩
  · rintro ⟨r,⟨ha,W,h,he⟩,rfl⟩
    exact ⟨ha,r.S,W,r.X,r.u,h,by rw [Run.joint,he]⟩

theorem marked_iff {α : Stable.Index} {b : Regular α.val} {μ : State}
    {Q : ProbabilityMeasure (Joint MarkedData)} :
    MarkedLaw.{u} (α := α) b γ μ Q ↔
      ∃ r : Run.{u} MarkedData, Marked α b γ μ r ∧ Q = r.joint μ := by
  constructor
  · rintro ⟨ha,S,N,X,v,h,rfl⟩
    exact ⟨⟨S,X,v,fullArray N .all,fullArray_meas_filtered N .all⟩,⟨ha,N,h,rfl⟩,rfl⟩
  · rintro ⟨r,⟨ha,N,h,he⟩,rfl⟩
    exact ⟨ha,r.S,N,r.X,r.u,h,by rw [Run.joint,he]⟩

theorem white_coordinates {S : G23.JointLaw.Space} (W : WhiteNoise S.P S.ℱ) :
    whiteRecord W = whiteArray W .all := (Group17.Noise.white_sheet_exact W).symm

/-- The Gaussian comparison needs no auxiliary Poisson process. -/
theorem white_same {S T : G23.JointLaw.Space.{u}} (W : WhiteNoise S.P S.ℱ)
    (V : WhiteNoise T.P T.ℱ) : S.P.map (whiteRecord W) = T.P.map (whiteRecord V) := by
  rw [white_coordinates W,white_coordinates V]
  refine IsProjectiveLimit.unique (α := fun _ : Sheet .all => ℝ)
    (P := fun I : Finset (Sheet .all) => (S.P.map (whiteArray W .all)).map I.restrict)
    (fun _ => rfl) ?_
  intro I
  classical
  change (T.P.map (whiteArray V .all)).map I.restrict = (S.P.map (whiteArray W .all)).map I.restrict
  rw [Measure.map_map I.measurable_restrict (whiteArray_meas W .all),
    Measure.map_map I.measurable_restrict (whiteArray_meas V .all)]
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (I.measurable_restrict.comp (whiteArray_meas W .all)),
    Measure.map_map L.continuous.measurable (I.measurable_restrict.comp (whiteArray_meas V .all))]
  let q := Pi.basisFun ℝ (↥I)
  have e (X : ↥I → ℝ) : L X = ∑ i, L (q i) * X i := by
    calc
      _ = L (∑ i, X i • q i) := by rw [show (∑ i, X i • q i) = X by simpa [q] using q.sum_repr X]
      _ = _ := by simp [map_sum,mul_comm]
  rw [show ⇑L = (fun X : ↥I → ℝ => ∑ i, L (q i) * X i) from funext e]
  exact (white_linear_cf V (fun i : I => i.val) (fun i => L (q i)) 1).trans
    (white_linear_cf W (fun i : I => i.val) (fun i => L (q i)) 1).symm

/-- The two original full stable arrays are limits of the very same
auxiliary sequence. This uses the proved marginal theorem only. -/
theorem marked_same {α : Stable.Index} {S T : G23.JointLaw.Space.{u}}
    (N : Stable.MarkedPRM α S.P S.ℱ) (J : Stable.MarkedPRM α T.P T.ℱ) :
    S.P.map (fullArray N .all) = T.P.map (fullArray J .all) := by
  have hp : ∀ n : ℕ, 0 < n + 1 := fun n => Nat.succ_pos n
  have hj : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have h₁ := (stable_noise_array_marginal (Pn := fun _ => S.P)
    (Fn := fun _ => S.ℱ) N (fun _ => N) hp hj .all).1.tendsto
  have h₂ := (stable_noise_array_marginal (Pn := fun _ => S.P)
    (Fn := fun _ => S.ℱ) J (fun _ => N) hp hj .all).1.tendsto
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h₁ h₂)

theorem white_common {b : Regular 2} {μ ν : State} {r s : Run.{u} WhiteData}
    (h : White b γ μ r) (k : White b γ ν s) :
    r.S.P.map r.A = s.S.P.map s.A := by
  obtain ⟨_,W,_,e⟩ := h
  obtain ⟨_,V,_,f⟩ := k
  rw [e,f]
  exact white_same W V

theorem marked_common {α : Stable.Index} {b : Regular α.val} {μ ν : State}
    {r s : Run.{u} MarkedData} (h : Marked α b γ μ r) (k : Marked α b γ ν s) :
    r.S.P.map r.A = s.S.P.map s.A := by
  obtain ⟨_,N,_,e⟩ := h
  obtain ⟨_,J,_,f⟩ := k
  rw [e,f]
  exact marked_same N J

variable [TopologicalSpace D] [PolishSpace D] [BorelSpace D]

def RawLimit (r : ℕ → Run D) (ρ : ProbabilityMeasure (Raw D)) :=
  TendstoInDistribution (fun n => (r n).raw) atTop id (fun n => (r n).S.P) (ρ : Measure (Raw D))

theorem extract {b : Regular a} {μ : State} {ν : ℕ → State} {r : ℕ → Run.{u} D}
    (h : Tendsto ν atTop (𝓝 μ)) (hs : ∀ n, (r n).input b γ (ν n))
    (common : ∀ n, (r n).S.P.map (r n).A = (r 0).S.P.map (r 0).A) :
    ∃ (φ : ℕ → ℕ) (ρ : ProbabilityMeasure (Raw D)), StrictMono φ ∧ RawLimit (r ∘ φ) ρ ∧
      (ρ : Measure (Raw D)).snd = (r 0).S.P.map (r 0).A := by
  unfold Run.input at hs
  choose d hd using hs
  have ht := Group02.RegDensity.tight_paths (Ω := fun n => (r n).S.Ω)
    (P := fun n => (r n).S.P) (F := fun n => (r n).S.ℱ) (d := d) (c := fun _ => b.val)
    (Z := fun n => (r n).X) (u := fun n => (r n).u) h hd
  have hm (n : ℕ) := SHEClosed.Actual.PathSpace.path_meas (Group02.RegDensity.pred (hd n))
    (Group02.RegDensity.represented (hd n))
  have ha : TendstoInDistribution (fun n => (r n).A) atTop (r 0).A
      (fun n => (r n).S.P) (r 0).S.P := by
    refine ⟨fun n => (r n).meas.aemeasurable,(r 0).meas.aemeasurable,?_⟩
    have hconst : Tendsto (fun _ : ℕ => ((r 0).S.P.map (r 0).A).toProbabilityMeasure)
        atTop (𝓝 ((r 0).S.P.map (r 0).A).toProbabilityMeasure) := tendsto_const_nhds
    have heq (n : ℕ) :
        ((r 0).S.P.map (r 0).A).toProbabilityMeasure =
        ((r n).S.P.map (r n).A).toProbabilityMeasure := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (common n).symm
    exact hconst.congr' (Eventually.of_forall heq)
  obtain ⟨ρ,φ,hφ,hl⟩ := (ht.pair (tight_of_distribution ha)).subseq
    (fun n => (hm n).prodMk (r n).meas)
  refine ⟨φ,ρ,hφ,hl,?_⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique (hl.continuous_comp continuous_snd).tendsto
      (ha.tendsto.comp hφ.tendsto_atTop))

/-- Remaining identification concerns only the density and full driver.
No weak convergence of any time evaluation, including the terminal times,
is part of this predicate. -/
def RawClosed (sol : State → Run.{u} D → Prop) : Prop :=
  ∀ {μ : State} {ν : ℕ → State} {r : ℕ → Run.{u} D}, Tendsto ν atTop (𝓝 μ) →
    (∀ n, sol (ν n) (r n)) → ∀ ρ : ProbabilityMeasure (Raw D), RawLimit r ρ →
    (ρ : Measure (Raw D)).snd = (r 0).S.P.map (r 0).A →
    ∃ l : Run.{u} D, sol μ l ∧ l.S.P.map l.raw = (ρ : Measure (Raw D))

open SHEClosed.Actual.Limit
section Scalar

variable {r : ℕ → Run.{u} D} {l : Run.{u} D} {ι : Type}

def JointRaw (r : ℕ → Run.{u} D) (l : Run.{u} D) : Prop :=
  TendstoInDistribution (fun n => (r n).raw) atTop l.raw (fun n => (r n).S.P) l.S.P

def ProxyLaw (r : ℕ → Run.{u} D) (l : Run.{u} D)
    (Y : ∀ n, (r n).S.Ω → ℝ) (Z : l.S.Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ f : Raw D → ℝ, Continuous f ∧
    (∀ᶠ n in atTop, (r n).S.P {ω | ε < |Y n ω - f ((r n).raw ω)|} ≤ η) ∧
    l.S.P {ω | ε < |Z ω - f (l.raw ω)|} ≤ η

section
variable [DecidableEq ι]
def mask (s : Finset ι) (y : ι → ℝ) (i : ι) := if i ∈ s then y i else 0

def extend (i : ι) (z : (Raw D × (ι → ℝ)) × ℝ) : Raw D × (ι → ℝ) :=
  (z.1.1,fun j => if j = i then z.2 else z.1.2 j)

theorem extend_cont (i : ι) : Continuous (extend (D := D) i) := by
  refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j => ?_)
  by_cases h : j = i
  · simpa only [ite_eq_left h] using (show Continuous
      (fun z : (Raw D × (ι → ℝ)) × ℝ => z.2) from continuous_snd)
  · simpa only [ite_eq_right h] using (show Continuous
      (fun z : (Raw D × (ι → ℝ)) × ℝ => z.1.2 j) from
        (continuous_apply j).comp (continuous_snd.comp continuous_fst))

theorem extend_apply (i : ι) (s : Finset ι) (x : Raw D) (y : ι → ℝ) :
    extend i ((x,mask s y),y i) = (x,mask (insert i s) y) := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases h : j = i
  · subst j; simp [extend,mask]
  · simp [extend,mask,h]
end

/-- Retain every driver channel at each step, with no independence assumption. -/
theorem graph_many [Fintype ι] (h : JointRaw r l)
    (Y : ∀ n, (r n).S.Ω → ι → ℝ) (Z : l.S.Ω → ι → ℝ)
    (hy : ∀ n i, AEMeasurable (fun ω => Y n ω i) (r n).S.P)
    (hz : ∀ i, AEMeasurable (fun ω => Z ω i) l.S.P)
    (happ : ∀ i, ProxyLaw r l (fun n ω => Y n ω i) (fun ω => Z ω i)) :
    TendstoInDistribution (fun n ω => ((r n).raw ω,Y n ω)) atTop
      (fun ω => (l.raw ω,Z ω)) (fun n => (r n).S.P) l.S.P := by
  classical
  unfold JointRaw at h
  have main (s : Finset ι) : TendstoInDistribution
      (fun n ω => ((r n).raw ω,mask s (Y n ω))) atTop (fun ω => (l.raw ω,mask s (Z ω)))
      (fun n => (r n).S.P) l.S.P := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 (y : ι → ℝ) : mask ∅ y = 0 := by ext; simp [mask]
      simp only [h0]
      exact h.continuous_comp (show Continuous (fun x : Raw D => (x,(0 : ι → ℝ))) from
        continuous_id.prodMk continuous_const)
    | @insert i s _ ih =>
      let := metrizableSpaceMetric (Raw D × (ι → ℝ))
      have hi := graph_law ih (Y := fun n ω => Y n ω i) (Y' := fun ω => Z ω i)
        (fun n => hy n i) (hz i) (by
          intro ε he η hη
          obtain ⟨f,hf,hn,hl⟩ := happ i ε he η hη
          exact ⟨f ∘ Prod.fst,hf.comp continuous_fst,hn,hl⟩)
      simpa only [Function.comp_def,extend_apply] using hi.continuous_comp (extend_cont i)
  have hu (y : ι → ℝ) : mask Finset.univ y = y := by ext; simp [mask]
  simpa only [hu] using main Finset.univ

variable {b : Regular a} {μ : State} {ν : ℕ → State}

theorem weak_data {q : Run.{u} D} (h : q.input b γ μ) :
    Paths.WeakData q.S.P q.S.ℱ a μ q.X q.u := by
  obtain ⟨d,h⟩ := h
  cases d with
  | white W =>
    change Series.WhitePath W b.val γ μ q.X q.u at h
    exact h.data
  | marked N =>
    change Series.MarkedPath N b.val γ μ q.X q.u at h
    exact h.data

theorem X_meas {q : Run.{u} D} (h : q.input b γ μ) (t : ℝ≥0) :
    Measurable (q.X t) :=
  ((weak_data h).adapted t).mono (q.S.ℱ.le t) le_rfl

theorem pair_cont (f : ℝ →ᵇ ℝ) : Continuous (fun x : State => Gaussian.pair x f) :=
  FiniteMeasure.continuous_integral f

/-- All terminal tests on one subsequence, followed by the weak finite-measure
projection theorem. The set s may be empty and its times need not be rational. -/
theorem blocks (hn : ∀ n, (r n).input b γ (ν n)) (hl : l.input b γ μ) (h : JointRaw r l)
    (hp : ∀ t : Positive, ∀ f : ℝ →ᵇ ℝ, SHEUnified.R2B.Test f →
      ProxyLaw r l (fun n ω => Gaussian.pair ((r n).X t.val ω) f)
        (fun ω => Gaussian.pair (l.X t.val ω) f)) (s : Finset Positive) :
    Tendsto (fun n => ((r n).joint (ν n)).map (G23.JointLaw.read s)) atTop
      (𝓝 ((l.joint μ).map (G23.JointLaw.read s))) := by
  classical
  let d := Fintype.card (↥s)
  let e : (↥s) ≃ Fin d := Fintype.equivFin _
  let x := fun (q : Run.{u} D) (ω : q.S.Ω) (i : Fin d) => q.X (e.symm i).val.val ω
  have hm (q : Run.{u} D) {ξ : State} (hq : q.input b γ ξ) : Measurable (x q) :=
    measurable_pi_iff.mpr fun _ => X_meas hq _
  have hi : TendstoInDistribution (fun n ω => ((r n).A ω,x (r n) ω)) atTop
      (fun ω => (l.A ω,x l ω)) (fun n => (r n).S.P) l.S.P := by
    refine SHEUnified.R2B.joint_of_tests (fun n => (hm _ (hn n)).aemeasurable)
      (hm _ hl).aemeasurable ?_
    intro k f hf
    let y := fun (q : Run.{u} D) (ω : q.S.Ω) (p : Fin k × Fin d) =>
      Gaussian.pair (x q ω p.2) (f p.1)
    have hy (q : Run.{u} D) {ξ : State} (hq : q.input b γ ξ) (p : Fin k × Fin d) :
        AEMeasurable (fun ω => y q ω p) q.S.P :=
      ((pair_cont (f p.1)).measurable.comp (X_meas hq (e.symm p.2).val.val)).aemeasurable
    have hg := graph_many h (fun n => y (r n)) (y l) (fun n => hy _ (hn n))
      (hy _ hl) (fun p => hp (e.symm p.2).val (f p.1) (hf p.1))
    exact hg.continuous_comp (show Continuous
      (fun z : Raw D × (Fin k × Fin d → ℝ) => (z.1.2,fun j i => z.2 (j,i))) from
        (continuous_snd.comp continuous_fst).prodMk
          (continuous_pi fun j => continuous_pi fun i =>
            (continuous_apply (j,i)).comp continuous_snd))
  let reorder := fun z : D × (Fin d → State) => ((fun i : (↥s) => z.2 (e i)),z.1)
  have hc : Continuous reorder :=
    (continuous_pi fun i => (continuous_apply (e i)).comp continuous_snd).prodMk continuous_fst
  have he (q : Run.{u} D) {ξ : State} (hq : q.input b γ ξ) :
      (q.joint ξ).map (G23.JointLaw.read s) =
      q.S.P.toProbabilityMeasure.map (reorder ∘ fun ω => (q.A ω,x q ω)) := by
    rw [Run.joint,law_read (weak_data hq) q.meas s]
    simp only [Function.comp_def,reorder,x,Equiv.symm_apply_apply]
  simp_rw [fun n => he (r n) (hn n),he l hl]
  exact (hi.continuous_comp hc).tendsto

open Unified.Mild (backward backward_good heat heat_cont heat_bound onTime)
open SHEClosed.Actual.PathSpace (coords)

def discrepancy (q : Run.{u} D) (ξ : State) (t : Positive) (f : ℝ →ᵇ ℝ) (ω : q.S.Ω) :=
  Gaussian.pair (q.X t.val ω) f - Gaussian.pair ξ (heat f t.val)

def AccurateSlice (q : Run.{u} D) (ξ : State) (b : Regular a) (γ : ℝ) (tiles : D → ArrayR)
    (t : Positive) (f : ℝ →ᵇ ℝ) (N : ℕ) (ε : ℝ) (η d : ℝ≥0∞) :=
  Accurate q.S.P address b.val γ (backward t.val t.val f) SHEClosed.Actual.PathSpace.read N
    q.field (tiles ∘ q.A) (discrepancy q ξ t f)
    (target b.val γ (backward t.val t.val f) SHEClosed.Actual.PathSpace.read) ε η d

def Control (sol : State → Run.{u} D → Prop) (b : Regular a) (γ : ℝ) (tiles : D → ArrayR) :=
  ∀ (t : Positive) (f : ℝ →ᵇ ℝ), SHEUnified.R2B.Test f →
  ∀ N : ℕ, t.val ≤ N → ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
    ∃ d : ℝ≥0∞, 0 < d ∧ ∀ (ξ : State) (q : Run.{u} D), sol ξ q →
      AccurateSlice q ξ b γ tiles t f N ε η d

private theorem near_proxy {U : Type*} [MeasurableSpace U] (P : Measure U)
    (x y : U → ℝ) (a c ε : ℝ) (ha : |a-c| < ε/2) :
    P {ω | ε < |x ω - (c + y ω)|} ≤ P {ω | ε/2 < |x ω - a - y ω|} := by
  apply measure_mono
  intro ω h
  change ε < |x ω - (c + y ω)| at h
  change ε/2 < |x ω - a - y ω|
  by_contra! he
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  obtain ⟨h₃,h₄⟩ := abs_lt.mp ha
  exact h.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- A fixed coefficient uses the target itself on *both* sides of
Portmanteau. Only the local L1 density is read by the gap event. -/
theorem slice_proxy {sol : State → Run.{u} D → Prop} {tiles : D → ArrayR}
    (hc : Continuous tiles) (ctrl : Control sol b γ tiles)
    (ha : Admissible a γ)
    (h : Tendsto ν atTop (𝓝 μ)) (hn : ∀ n, sol (ν n) (r n)) (hl : sol μ l)
    (hr : JointRaw r l) (t : Positive) (f : ℝ →ᵇ ℝ) (hf : SHEUnified.R2B.Test f) :
    ProxyLaw r l (fun n ω => Gaussian.pair ((r n).X t.val ω) f)
      (fun ω => Gaussian.pair (l.X t.val ω) f) := by
  intro ε he η hη
  obtain ⟨N,hN⟩ := exists_nat_ge t.val
  obtain ⟨d,hd,hacc⟩ := ctrl t f hf N hN (ε/2) (half_pos he) η hη
  have hraw : TendstoInDistribution (fun n => (r n).field) atTop l.field
      (fun n => (r n).S.P) l.S.P := by
    unfold JointRaw at hr
    have hh := hr.continuous_comp (show Continuous (Prod.fst : Raw D → Density) from continuous_fst)
    exact hh
  let g := backward t.val t.val f
  have hg : Unified.Mild.Good g := backward_good _ _ _
  obtain ⟨K,m,hKm⟩ := net (l.S.P.map l.field) b.val ha hg coords N hd hd
  let U := stencil b.val γ g SHEClosed.Actual.PathSpace.read N K m
  let bad := {x | d ≤ gap a N (target b.val γ g SHEClosed.Actual.PathSpace.read x) (U x)}
  have hclosed : IsClosed bad := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    have hs : Tendsto (fun y => gap a N (U y) (U x)) (𝓝 x) (𝓝 0) :=
      simple_cont b.val ha.pos ha.sub.le ha.lower.le ha.low ha.high hg coords x N K m
    exact (gap_event ha.lower.le (target_cont b.val ha hg coords x N) hs
      (lt_of_not_ge hx)).mono fun _ hy => not_le.mpr hy
  change (l.S.P.map l.field) bad < d at hKm
  rw [Measure.map_apply_of_aemeasurable hraw.aemeasurable_limit hclosed.measurableSet] at hKm
  have good := eventually_lt_of_limsup_lt ((closed_limsup hraw hclosed).trans_lt hKm)
  let c := fun ξ : State => Gaussian.pair ξ (heat f t.val)
  have ht : Tendsto (fun n => c (ν n)) atTop (𝓝 (c μ)) :=
    FiniteMeasure.tendsto_integral_of_continuous_of_norm_le ‖f‖
      (f := heat f t.val) ((heat_cont f).comp (continuous_const.prodMk continuous_id))
      (heat_bound f _) h
  let V := proxy address b.val γ g SHEClosed.Actual.PathSpace.read N K m
  have hv : Continuous V := proxy_cont address b.val ha hg coords N K m
  refine ⟨fun z => c μ + V (z.1,tiles z.2),
    continuous_const.add (hv.comp (continuous_fst.prodMk (hc.comp continuous_snd))),?_,?_⟩
  · filter_upwards [good,ht.eventually (Metric.ball_mem_nhds (c μ) (half_pos he))] with n h₁ h₂
    have hcn : |c (ν n) - c μ| < ε/2 := by simpa only [Metric.mem_ball,Real.dist_eq] using h₂
    exact (near_proxy (r n).S.P (fun ω => Gaussian.pair ((r n).X t.val ω) f)
      (fun ω => V ((r n).field ω,tiles ((r n).A ω))) (c (ν n)) (c μ) ε hcn).trans
      (hacc _ _ (hn n) K m h₁.le)
  · exact (near_proxy l.S.P (fun ω => Gaussian.pair (l.X t.val ω) f)
      (fun ω => V (l.field ω,tiles (l.A ω))) (c μ) (c μ) ε
      (by simpa using half_pos he)).trans (hacc _ _ hl K m hKm.le)

/-- Reading a controlled grid is continuous on the full, untruncated array. -/
def whiteTiles (x : WhiteData) : ArrayR :=
  coordinates (fun n p y => if hp : 2 ≤ p.1 then y (tileSheet n p hp) else 0) x

theorem whiteTiles_cont : Continuous whiteTiles := by
  apply continuous_pi
  intro i
  unfold whiteTiles coordinates
  cases Encodable.decode (α := ℕ × Node) i with
  | none => exact continuous_const
  | some z =>
    rcases z with ⟨n,p⟩
    by_cases hp : 2 ≤ p.1
    · simp only [hp,ite_true,dite_true]
      exact continuous_apply (tileSheet n p hp)
    · simp only [hp,ite_false]
      exact continuous_const

theorem markedTiles_cont : Continuous tileProjection := by
  apply continuous_pi
  intro i
  unfold tileProjection coordinates
  cases Encodable.decode (α := ℕ × Node) i with
  | none => exact continuous_const
  | some z =>
    rcases z with ⟨n,p⟩
    by_cases hp : 2 ≤ p.1
    · simp only [hp,ite_true,dite_true]
      exact (continuous_apply (tileSheet n p hp)).comp continuous_fst
    · simp only [hp,ite_false]
      exact continuous_const

section Equations
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} [F.IsComplete P] [F.IsRightContinuous]
    {v : Paths.Field Ω} {W : WhiteNoise P F} {α : Stable.Index} {J : Stable.MarkedPRM α P F}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem white_recorded (W : WhiteNoise P F) :
    WhiteRecord W address (whiteTiles ∘ whiteRecord W) := by
  intro n p hp
  filter_upwards with ω
  rw [Function.comp_apply,whiteTiles,coordinate_at _ _ hp]
  simp only [hp,dite_true,whiteRecord,Gaussian.driver,tileSheet,startQ,stopQ,edgeQ_eq,
    G23.JointLaw.cell,SHEClosed.Actual.Limit.cell,start,stop]

theorem marked_recorded (J : Stable.MarkedPRM α P F) :
    StableRecord J address (tileProjection ∘ fullArray J .all) := by
  intro n p hp
  obtain ⟨I,hI,h⟩ := stable_record J n p hp
  refine ⟨I,hI,?_⟩
  filter_upwards [h,stable_eq_projection J] with ω hω hw
  exact hω.trans (congrFun hw _)

/-- Extend the observation horizon to an integer without changing the
white integral. The integrand is killed at the original real t. -/
theorem white_after (w : Gaussian.Multiplier W 1 v) (t T : ℝ≥0) (ht : t ≤ T) (f : ℝ →ᵇ ℝ) :
    w.noise T (backward t t f) =ᵐ[P] w.noise t (backward t t f) := by
  have hg := backward_good t t f
  have e (k : ℕ) : w.part hg k T = w.part hg k t := by
    unfold Gaussian.Multiplier.part integralUpTo predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    change (timeWindow_memLp (w.stopMem hg k) 0 T).toLp _ =
      (timeWindow_memLp (w.stopMem hg k) 0 t).toLp _
    apply MemLp.toLp_congr
    filter_upwards with p
    simp only [zeroExtendField,timeWindow,stopField,Gaussian.integrand,backward,onTime,
      indicator,mem_Ioc]
    split_ifs <;> (try simp only [zero_mul,mul_zero]) <;> grind
  filter_upwards [w.stopCover,ae_all_iff.mpr fun k => w.noise_part hg k T,
    ae_all_iff.mpr fun k => w.noise_part hg k t] with ω hw hT ht'
  obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  rw [hT k hk.le,ht' k ((WithTop.coe_le_coe.mpr ht).trans hk.le),e k]

open Stable in
theorem jump_after {I : ℝ≥0 → Ω → ℝ} (t T : ℝ≥0) (ht : t ≤ T) (f : ℝ →ᵇ ℝ)
    (hi : Compensated J (timeMarkField 1 v (backward t t f)) I) :
    I T =ᵐ[P] I t := by
  have hu := hi.after t
  have hz : (futureSet t (univ : Set Ω)).indicator
      (timeMarkField 1 v (backward t t f)) = 0 := by
    funext z
    by_cases hx : t < z.2.1
    · simp [futureSet,hx,timeMarkField,backward,onTime,hx.not_ge]
    · simp [futureSet,hx]
  rw [hz] at hu
  filter_upwards [hu.unique (Compensated.zero J)] with ω hw
  exact sub_eq_zero.mp (show I T ω - I t ω = 0 by
    simpa only [min_eq_left ht,Pi.zero_apply] using hw T)

open Stable in
theorem lift_eq (c : Scheme α.val) (γ : ℝ) (v : Paths.Field Ω) (g : Unified.Mild.Test) :
    lift positive (target c γ g (slices v)) = timeMarkField 1 (amplitude c γ v) g := by
  funext z
  cases c <;> simp [lift,positive,target,timeMarkField,slices,finalValue,amplitude]
end Equations

theorem admissible {q : Run.{u} D} (h : q.input b γ μ) : Admissible a γ := by
  have ha := (Group02.RegDensity.input h.choose_spec).2
  exact ⟨ha.lower,ha.upper,ha.power,ha.sub⟩

theorem white_control (b : Regular 2) (γ : ℝ) :
    Control (White.{u} b γ) b γ whiteTiles := by
  intro t f hf N hN ε he η hη
  obtain ⟨d,hd,h1,ht⟩ := white_small he hη
  refine ⟨d,hd,?_⟩
  intro ξ q hs
  have hin := white_input hs
  have ha := admissible hin
  have hv := Group02.RegDensity.pred hin.choose_spec
  have hr := Group02.RegDensity.represented hin.choose_spec
  obtain ⟨_,W,hX,hA⟩ := hs
  have hp : Series.WhitePath W b.val γ ξ q.X q.u :=
    ⟨⟨ha.power,ha.sub⟩,hX.choose,hX.choose_spec⟩
  obtain ⟨p,j,hj⟩ := (white_regularized_bounds hp le_rfl).2 t.val t.property f hf
  obtain ⟨w,_⟩ := SHEClosed.Actual.realized_white W b.val ha.power ha.sub hv
    (represented_local coords hr hv)
  have hg := backward_good t.val t.val f
  have hrec : WhiteRecord W address (whiteTiles ∘ q.A) := by rw [hA]; exact white_recorded W
  have hh : discrepancy q ξ t f =ᵐ[q.S.P] w.noise N (backward t.val t.val f) := by
    filter_upwards [hj,white_after w t.val N hN f] with ω hω hw
    rw [hw,discrepancy,hω,add_sub_cancel_left]
    simp only [Gaussian.Multiplier.noise,dite_eq_left hg]
  have hw := white_accurate b.val ha hv w hrec hg N he h1 ht
  intro K m hbad
  refine le_trans (measure_mono_ae ?_)
    (change_paths b.val γ (backward t.val t.val f) coords hr hv (Or.inr ⟨rfl,rfl⟩) hw K m hbad)
  filter_upwards [hh] with ω hω
  simp only [hω,Run.field,imp_self]

open Stable in
theorem marked_control {α : Stable.Index} (b : Regular α.val) (γ : ℝ) :
    Control (Marked.{u} α b γ) b γ tileProjection := by
  intro t f hf N hN ε he η hη
  obtain ⟨d,hd,ht⟩ := modulus_small (zero_lt_one.trans α.property.1)
    (BridgeScale.C_lt_top α).ne he hη
  refine ⟨d,hd,?_⟩
  intro ξ q hs
  have hin := marked_input hs
  have ha := admissible hin
  have hv := Group02.RegDensity.pred hin.choose_spec
  have hr := Group02.RegDensity.represented hin.choose_spec
  obtain ⟨_,J,hX,hA⟩ := hs
  have hp : Series.MarkedPath J b.val γ ξ q.X q.u :=
    ⟨⟨ha.power,ha.sub⟩,hX.choose,hX.choose_spec⟩
  obtain ⟨I,hI,hj⟩ := (marked_regularized_bounds hp le_rfl).2 t.val t.property f hf
  have hg := backward_good t.val t.val f
  have hrec : StableRecord J address (tileProjection ∘ q.A) := by rw [hA]; exact marked_recorded J
  have hh : discrepancy q ξ t f =ᵐ[q.S.P] I N := by
    filter_upwards [hj,jump_after t.val N hN f hI] with ω hω hw
    rw [hw,discrepancy,hω,add_sub_cancel_left]
  rw [← lift_eq] at hI
  exact change_paths b.val γ (backward t.val t.val f) coords hr hv (Or.inr ⟨rfl,rfl⟩)
    (jump_accurate (measurable_id.max measurable_const) (BridgeScale.C_lt_top α).ne
      (fun x => (BridgeScale.cost_scale α x).le) (stable_array hrec) b.val ha hg hv
      (target_borel b.val ha hg hv) hI hh he ht)

/-- Read the identified raw law on its own filtered probability space. -/
theorem identified {ρ : ProbabilityMeasure (Raw D)} (h : RawLimit r ρ)
    (hl : l.input b γ μ) (he : l.S.P.map l.raw = (ρ : Measure (Raw D))) :
    JointRaw r l := by
  unfold RawLimit at h
  have hm : Measurable l.raw :=
    (SHEClosed.Actual.PathSpace.path_meas (Group02.RegDensity.pred hl.choose_spec)
      (Group02.RegDensity.represented hl.choose_spec)).prodMk l.meas
  refine ⟨h.forall_aemeasurable,hm.aemeasurable,?_⟩
  have hw : (l.S.P.map l.raw).toProbabilityMeasure =
      ((ρ : Measure (Raw D)).map id).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Measure.coe_toProbabilityMeasure,Measure.map_id,he]
  rw [hw]
  exact h.tendsto

def AllBlocks (law : State → ProbabilityMeasure (Joint D) → Prop) : Prop :=
  ∀ (μ : State) (ν : ℕ → State), Tendsto ν atTop (𝓝 μ) →
    ∀ L : ℕ → ProbabilityMeasure (Joint D), (∀ n, law (ν n) (L n)) →
    ∃ (φ : ℕ → ℕ) (R : ProbabilityMeasure (Joint D)), StrictMono φ ∧ law μ R ∧
    ∀ s : Finset Positive, Tendsto (fun k => (L (φ k)).map (G23.JointLaw.read s)) atTop
      (𝓝 (R.map (G23.JointLaw.read s)))

theorem AllBlocks.fixed {law : State → ProbabilityMeasure (Joint D) → Prop}
    (h : AllBlocks law) : FixedLimit law := by
  intro μ ν hm L hL s
  obtain ⟨φ,R,hφ,hR,hw⟩ := h μ ν hm L hL
  exact ⟨φ,R,hφ,hR,hw s⟩

/-- One extraction before quantifying over finite time sets.
The only unresolved input to each instantiation is raw identification. -/
theorem all_blocks {sol : State → Run.{u} D → Prop}
    {law : State → ProbabilityMeasure (Joint D) → Prop} {tiles : D → ArrayR}
    (equiv : ∀ {ξ Q}, law ξ Q ↔ ∃ q : Run.{u} D, sol ξ q ∧ Q = q.joint ξ)
    (input : ∀ {ξ q}, sol ξ q → q.input b γ ξ)
    (common : ∀ {ξ ξ' q q'}, sol ξ q → sol ξ' q' → q.S.P.map q.A = q'.S.P.map q'.A)
    (hc : Continuous tiles) (ctrl : Control sol b γ tiles)
    (close : RawClosed sol) : AllBlocks law := by
  intro μ ν h L hL
  choose r hs he using fun n => equiv.mp (hL n)
  obtain ⟨φ,ρ,hφ,hl,hm⟩ := extract h (fun n => input (hs n)) (fun n => common (hs n) (hs 0))
  have hν := h.comp hφ.tendsto_atTop
  obtain ⟨l,hsol,hraw⟩ := close hν (fun n => hs (φ n)) ρ hl
    (hm.trans (common (hs 0) (hs (φ 0))))
  have hr := identified hl (input hsol) hraw
  refine ⟨φ,l.joint μ,hφ,equiv.mpr ⟨l,hsol,rfl⟩,?_⟩
  intro s
  simp_rw [he]
  exact blocks (fun n => input (hs (φ n))) (input hsol) hr
    (slice_proxy hc ctrl (admissible (input hsol)) hν (fun n => hs (φ n)) hsol hr) s

theorem white_all (b : Regular 2) (γ : ℝ) (h : RawClosed (White.{u} b γ)) :
    AllBlocks (WhiteLaw.{u} b γ) :=
  all_blocks white_iff white_input white_common whiteTiles_cont (white_control b γ) h

theorem marked_all {α : Stable.Index} (b : Regular α.val) (γ : ℝ)
    (h : RawClosed (Marked.{u} α b γ)) : AllBlocks (MarkedLaw.{u} (α := α) b γ) :=
  all_blocks marked_iff marked_input marked_common markedTiles_cont (marked_control b γ) h

theorem white_fixed (b : Regular 2) (γ : ℝ) (h : RawClosed (White.{u} b γ)) :
    FixedLimit (WhiteLaw.{u} b γ) := (white_all b γ h).fixed

theorem marked_fixed {α : Stable.Index} (b : Regular α.val) (γ : ℝ)
    (h : RawClosed (Marked.{u} α b γ)) : FixedLimit (MarkedLaw.{u} (α := α) b γ) :=
  (marked_all b γ h).fixed

end Scalar
end G23.FixedProjection
end

#check @G23.FixedProjection.RawLimit
#print axioms G23.FixedProjection.RawLimit
#check @G23.FixedProjection.RawClosed
#print axioms G23.FixedProjection.RawClosed
#check @G23.FixedProjection.AllBlocks
#print axioms G23.FixedProjection.AllBlocks
#check @G23.FixedProjection.extract
#print axioms G23.FixedProjection.extract
#check @G23.FixedProjection.blocks
#print axioms G23.FixedProjection.blocks
#check @G23.FixedProjection.slice_proxy
#print axioms G23.FixedProjection.slice_proxy
#check @G23.FixedProjection.white_control
#print axioms G23.FixedProjection.white_control
#check @G23.FixedProjection.marked_control
#print axioms G23.FixedProjection.marked_control
#check @G23.FixedProjection.all_blocks
#print axioms G23.FixedProjection.all_blocks
#check @G23.FixedProjection.white_all
#print axioms G23.FixedProjection.white_all
#check @G23.FixedProjection.marked_all
#print axioms G23.FixedProjection.marked_all
#check @G23.FixedProjection.white_fixed
#print axioms G23.FixedProjection.white_fixed
#check @G23.FixedProjection.marked_fixed
#print axioms G23.FixedProjection.marked_fixed
