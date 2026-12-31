import STV8DriverPath

/-! A version of the stopped mass and backward tests read from the
same measure. Equalities to that measure hold at deterministic times,
while all pathwise claims refer to the chosen versions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint Unified.Stable
open FarPair (clk cut mark ds)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

variable {j : Stable.Index} {V : MarkedPRM j P F}
    {g : Ω → ℝ≥0 → ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {L : Ω → Point → ℝ}

variable {p : Origin Ω K q J} {M : ℝ≥0 → Ω → ℝ}


structure View (V : MarkedPRM j P F) (p : Origin Ω K q J)
    (M : ℝ≥0 → Ω → ℝ) where
  live : ℝ≥0 → Ω → ℝ
  read : ℝ≥0 → ℝ≥0 → Ω → ℝ
  version : ∀ r ∈ Icc p.t 2, live r =ᵐ[P] p.mass r
  paired : ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, read v r =ᵐ[P] p.test v r
  rc : Right P p.t 2 live
  dom : ∀ u ∈ Icc p.t 2, live u ≤ᵐ[P] M u
  xm : ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, Measurable[F r] (read v r)
  xn : ∀ v ∈ Icc p.t 2, ∀ᵐ z ∂P, ∀ r ∈ Icc p.t v, 0 ≤ read v r z
  loc : ∀ v ∈ Icc p.t 2, LocalOn P F p.t v (read v)
  drive : StableTests V p.t p.ball read

namespace View
variable (d : View V p M)

include d in
theorem mn (hr : r ∈ Icc p.t 2) : 0 ≤ᵐ[P] M r := by
  filter_upwards [d.version r hr,d.dom r hr] with z hv hd
  exact (show 0 ≤ p.mass r z from measureReal_nonneg).trans (hv.symm.le.trans hd)

theorem endpoint (hv : v ∈ Icc p.t 2) : d.read v v =ᵐ[P] d.live v := by
  filter_upwards [d.paired v hv v ⟨hv.1,le_rfl⟩,d.version v hv] with z hp hm
  exact hp.trans ((p.endpoint hv z).trans hm.symm)

theorem bound (hv : v ∈ Icc p.t 2) (hr : r ∈ Icc p.t v) : d.read v r ≤ᵐ[P] d.live r := by
  filter_upwards [d.paired v hv r hr,d.version r ⟨hr.1,hr.2.trans hv.2⟩] with z hp hm
  exact hp.le.trans ((p.bound r v z).trans hm.symm.le)

def trial (u₀ : Trial P F q H a K A (s J)) (time : p.t = u₀.t)
    (S : Set Ω) (mc : MeasurableSet[F p.t] S)
    (mart : Martingale (fun u : Icc p.t (2:ℝ≥0) => M u.val) (interval F p.t 2) P)
    (cap : ∀ᵐ w ∂P, M p.t w ≤ A*(s J)^a) : Trial P F q H a K A (s J) where
  t := p.t
  x := p.x
  tx := p.tx
  J := p.ball
  step := calendar_step p.small p.tx.1
  w := u₀.w
  wm := by rw [time]; exact u₀.wm
  wb := u₀.wb
  cut := S
  mc := mc
  M := M
  mart := mart
  mn := fun _ hr => d.mn hr
  exitBound := cap
  mass := d.live
  dom := d.dom
  X := d.read
  xm := d.xm
  xn := d.xn
  loc := d.loc
  endpoint := fun _ hv => d.endpoint hv
  bound := fun _ hv _ hr => d.bound hv hr

end View
open DS5.RealRows.Sign.Elapsed (future atCut)
variable [F.IsComplete P] [F.IsRightContinuous]
    {u₀ : Trial P F q H a K A (s J)} {ν : Ω → State}

def Killed.view (d : Killed V u₀ ν Z) (hk : 0 < K) (small : s J ≤ 1/8)
    (idM : ∀ r ∈ Icc u₀.t 2, Z (r-u₀.t) =ᵐ[P] M r) :
    View V (d.origin hk small) M where
  live := d.live
  read := d.read
  version := fun _ hr => d.version hk small hr
  paired := fun _ hv _ hr => d.paired hk small hv hr
  rc := d.right
  dom := fun r hr => (d.below hr).trans (idM r hr).le
  xm := fun _ hv r hr => ((d.query_mart hv).stronglyMeasurable ⟨r,hr⟩).measurable
  xn := by
    intro v hv
    filter_upwards [(d.terminal hv).simultaneous] with z hz r hr
    exact (hz.2 _ (tsub_le_tsub_right hr.2 u₀.t)).1
  loc := fun _ hv => d.query_local hv
  drive := (d.physical hk small).stable

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.View.trial
#print axioms DS5.RealRows.Sign.Killed.view
