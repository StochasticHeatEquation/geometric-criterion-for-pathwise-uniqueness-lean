import Unified.Local17.WeightedExtraction

/-!
Normalized resolvent to a discrete eigenfunction, for the first paragraph
of positive-discrete-zoom-eigenfunction-proof (25b7dffd). The spaces X j
and the extensions U are supplied by the compact vague closure argument.
The uniform convergence and the eigenfunction are conclusions.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BoundedContinuousFunction

noncomputable section
namespace Unified.Local17

variable {E : Type*} [MeasurableSpace E] {P : Kernel E E} {Y Z : E → ℝ}
    {q r M C η θ : ℝ} {d : Option E → Option E → ℝ}
    {l D : ℕ → ℝ} {h : ℕ → E → ℝ}

theorem zoom_extraction
    (my : Measurable Y) (mz : Measurable Z)
    (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 < Z x) (hyz : ∀ x, Z x ≤ Real.sqrt 128 * Y x)
    (ht : θ ∈ Ioo (0 : ℝ) 1) (hd : ∀ x y, 0 ≤ d x y)
    (hz' : ∀ x y, |extZero Z x - extZero Z y| ≤ Real.sqrt 128 * d x y)
    (sub : ∀ x, P x univ ≤ 1) (hq : 0 ≤ q) (hr : q < r) (hm : 0 < M)
    (sm : Smoothing P (mainWeight Y Z) (modulus Y d θ))
    (drift : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ x ∉ box Y Z M,
      act P (auxWeight Y Z u) x ≤ q * auxWeight Y Z u x)
    (hc : 0 < C) (he : η ∈ Ioo (0 : ℝ) 1) (iy : ∀ x, Integrable Y (P x))
    (moment : ∀ x, act P Y x ≤ C * Z x ^ (1-η) * Y x ^ η)
    (hs : ∀ n, admissibleSum P Y Z r (l n) (D n) (h n))
    (tl : Tendsto l atTop (𝓝 r)) (td : Tendsto D atTop atTop)
    {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)] [∀ j, CompactSpace (X j)]
    (emb : ∀ j : ℕ, {x // Y x ≤ j} → X j)
    (U : ∀ j : ℕ, ℕ → X j →ᵇ ℝ)
    (ext : ∀ j n x hx, U j n (emb j ⟨x, hx⟩) = normalize (D n) (h n) x)
    (bd : ∀ j, ∃ B : ℝ, ∀ n x, |U j n x| ≤ B)
    (eqc : ∀ j, Equicontinuous (fun g : range (U j) => (g.val : X j → ℝ))) :
    ∃ (φ : ℕ → ℕ) (F : E → ℝ) (G : ∀ j, X j →ᵇ ℝ), StrictMono φ ∧
      (∀ j, Tendsto (fun n => U j (φ n)) atTop (𝓝 (G j))) ∧
      (∀ j x hx, G j (emb j ⟨x,hx⟩) = F x) ∧
      WeightedLimit (mainWeight Y Z) (fun n => normalize (D (φ n)) (h (φ n))) F ∧
      Measurable F ∧ HasWeightedNorm (mainWeight Y Z) F 1 ∧
      (∃ S : ℝ, 0 ≤ S ∧ Osc (modulus Y d θ) F S) ∧
      RelativeDecay Y Z (fun _ : Unit => F) ∧
      ∀ x, 0 ≤ F x ∧ F x ≤ mainWeight Y Z x ∧ Integrable F (P x) ∧ act P F x = r * F x := by
  let f := fun n => normalize (D n) (h n)
  have zn (x) := (hz x).le
  have jn (x) : 0 ≤ (probe ∘ Z) x := (probe_bounds (zn x)).1
  have hv : ∀ x, 0 < mainWeight Y Z x := weight_pos hy zn _ _
  have iv := integrable_weight my mz hy zn sub iy
    (show (1/4 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num) 8
  have rp := hq.trans_lt hr
  obtain ⟨⟨S, s0, osc⟩, tails⟩ := normalized_resolvent_bounds my mz hy hz hyz ht hd hz'
    sub hq hr hm sm drift hc he iy moment hs
  have nn (n x) : 0 ≤ f n x := by
    obtain ⟨hl, hd', hn, hs'⟩ := hs n
    obtain ⟨lo, le, _⟩ := normalized_bounds hv jn (rp.trans hl)
      (zero_lt_one.trans_le hd') hn (hs'.pointwise hv) 0 x
    exact lo.trans le
  have tailAbs : RelativeDecay Y Z (fun n x => |f n x|) := by
    simp_rw [abs_of_nonneg (nn _ _)]
    exact tails
  obtain ⟨φ,F,G,hφ,unif,agree,t⟩ :=
    weighted_extraction (f := f) hy zn hyz tailAbs emb U ext bd eqc
  have pt := t.pointwise hv
  have tailφ : RelativeDecay Y Z (fun n => f (φ n)) := by
    intro ε hε
    filter_upwards [tails ε hε] with L b
    exact fun n => b (φ n)
  obtain ⟨mf, one, eig⟩ := extracted_resolvent_eigen (l := l ∘ φ) (D := D ∘ φ) (h := h ∘ φ)
    hv iv (measurable_probe mz) jn (probe_iterable mz zn sub) rp
    (fun n => (hs (φ n)).1) (fun n => (hs (φ n)).2.1)
    (tl.comp hφ.tendsto_atTop) (td.comp hφ.tendsto_atTop)
    (fun n => (hs (φ n)).2.2.1) (fun n => (hs (φ n)).2.2.2) t
  exact ⟨φ,F,G,hφ,unif,agree,t,mf,one,⟨S,s0,osc_limit pt (fun n => (osc (φ n)).1)⟩,
    decay_limit tailφ pt,eig⟩

end Unified.Local17
