import Unified.ManyLog.Slab

/-! many-samples-proof. Fixed constants precede the grid and the sequence.
The hypotheses are the actual upstream estimates and restart identities. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.ManyLog
open G23.Sampling
universe u₁
variable {α γ : ℝ} (d : Data α γ) (w : Windows) (e : Errors.{u₁} α γ w)

/-- L09. Only the terminal Laplace errors at this N are used. -/
def Localized (c : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ p : ℕ → Pair.{u₁} α γ, ∀ K : ℕ → ℝ, Sampling d p K →
    Small p (e.terminals N) →
    Below (fun _ => c*N)
      (fun n => ∑ i ∈ band N, w.weight α γ i * w.ancestor (p n) i)

/-- L36. Only the first ordinary error at this i is used here. -/
def First (c : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ p : ℕ → Pair.{u₁} α γ, ∀ K : ℕ → ℝ, Sampling d p K →
    MaxSmall p → Small p [e.observe i] →
    Below (fun n => c * w.ancestor (p n) i) (fun n => w.firstMass (p n) i)

/-- Only deterministic-time disintegration remains. Joint versions
and iterated integrability were proved separately on the given pair. -/
def Restarted : Prop :=
  ∀ᶠ i in atTop, ∀ l < w.J d i, ∀ p : Pair.{u₁} α γ,
    ∀ t ∈ Icc (5/4:ℝ) (3/2), ∀ x ∈ Icc (-2:ℝ) 2,
      Nonempty (w.Restart d p i l t x)

def Many (c : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ p : ℕ → Pair.{u₁} α γ, ∀ K : ℕ → ℝ, Sampling d p K →
    MaxSmall p → Small p (e.many d N) →
      Below (fun _ => c*N) (fun n => ∑ i ∈ band N, w.values d p i n)

theorem second_visit (hr : Restarted.{u₁} d w) :
    ∀ᶠ i in atTop, ∀ l : Fin (w.J d i), ∀ p : ℕ → Pair.{u₁} α γ, MaxSmall p →
      Small p [e.repeatVisit d i l] →
      Below (fun n => w.coeff d i * w.firstMass (p n) i)
        (fun n => w.sample d (p n) i l) := by
  filter_upwards [hr] with i hi
  intro l p small error
  apply below_of_tolerance
  intro ε hε
  have hβ := w.coeff_pos d i
  have hm : Tendsto (fun n => w.coeff d i * w.largeMass (p n) i) atTop (𝓝 0) := by
    simpa only [Windows.largeMass,mul_zero] using
      (small (w.massUnit α γ i) (w.mass_pos α γ i)).const_mul (w.coeff d i)
  filter_upwards [hm.eventually (gt_mem_nhds (half_pos hε)),
    Small.second (e:=e) (d:=d) (i:=i) (l:=l) error (half_pos hε)] with n hn he
  have ker := hi l l.isLt (p n)
  have hf := w.first_int d (p n) i
  have hg := w.sample_int d (p n) i l
  have he' : w.coeff d i * w.largeMass (p n) i + ε/2 ≤ ε := by linarith
  refine (sub_le_sub_left he' _).trans (slab_bound hf hg ?_)
  intro t ht x hx
  obtain ⟨k⟩ := ker t ht x hx
  exact w.point_transfer d (p n) i l l.isLt ht k (half_pos hε)
    (he x (abs_le.mpr hx))

theorem many_fixed {cA cF : ℝ} (hF : 0 < cF)
    (ancestor : Localized d w e cA) (first : First d w e cF)
    (restart : Restarted.{u₁} d w) : Many d w e (w.second*cF*cA) := by
  filter_upwards [ancestor,band_large first,band_large (second_visit d w e restart),
    band_large ((w.J_large d).eventually (eventually_ge_atTop 1))] with N hA hFst hS hJ
  intro p K hp small errs
  have term : Small p (e.terminals N) :=
    errs.restrict fun _ h => List.mem_append.mpr (.inl h)
  have visits (i) (hi : i ∈ band N) : Small p (e.visits d i) :=
    errs.restrict fun _ h => e.visits_mem d hi h
  refine sum_grids (N:=N) (J:=w.J d) (η:=w.η d) (W:=w.weight α γ)
    (A:=fun i n => w.ancestor (p n) i) (E:=fun i n => w.firstMass (p n) i)
    (S:=fun i l n => w.sample d (p n) i l)
    (fun i hi => ⟨hJ i hi,w.eta_positive d i,w.weight_pos α γ i⟩)
    hF w.second_pos (hA p K hp term) ?_ ?_
  · intro i hi
    exact hFst i hi p K hp small ((visits i hi).single List.mem_cons_self)
  · intro i hi l hl
    let j : Fin (w.J d i) := ⟨l,hl⟩
    have mem : e.repeatVisit d i j ∈ e.visits d i :=
      List.mem_cons.mpr (.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))
    exact hS i hi j p small ((visits i hi).single mem)

/-- The positive constants here have no n, i, N, t, x or l arguments. -/
def Inputs (d : Data α γ) : Prop :=
  ∃ w : Windows, ∃ e : Errors.{u₁} α γ w, ∃ cA cF : ℝ, 0 < cA ∧ 0 < cF ∧
    Localized d w e cA ∧ First d w e cF ∧ Restarted.{u₁} d w

theorem many_samples (inputs : Inputs.{u₁} d) :
    ∃ w : Windows, ∃ e : Errors.{u₁} α γ w, ∃ c : ℝ, 0 < c ∧ Many d w e c := by
  obtain ⟨w,e,cA,cF,ha,hf,anc,fst,r⟩ := inputs
  exact ⟨w,e,w.second*cF*cA,mul_pos (mul_pos w.second_pos hf) ha,
    many_fixed d w e hf anc fst r⟩

end Unified.ManyLog
