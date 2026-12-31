import Mathlib.MeasureTheory.Measure.GiryMonad
import Unified.Theory11.LocalStrong

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {V : ℕ → Ω → Path D} {τ : Ω → WithTop ℝ≥0} {Y : Ω → Path D}

/-- A total Borel decoder on the space of countable hit tests. -/
def decode (D : Finset ℤ) (c : Tests → ℕ) : List (Mark D) := by
  classical
  exact if h : ∃ l : List (Mark D), Strict l ∧ hit l = c then h.choose else []

lemma decode_hit (h : Strict ms) : decode D (hit ms) = ms := by
  classical
  have he : ∃ l : List (Mark D), Strict l ∧ hit l = hit ms := ⟨ms,h,rfl⟩
  rw [decode,dite_eq_left he]
  exact strict_eq he.choose_spec.1 h (hit_ext he.choose_spec.2)

lemma decode_measurable (D : Finset ℤ) : Measurable (decode D) := by
  classical
  intro E hE
  have h (A : Set (List (Mark D))) (ha : MeasurableSet A) (hn : [] ∉ A) :
      MeasurableSet (decode D ⁻¹' A) := by
    have he : decode D ⁻¹' A = hit '' ({l | Strict l} ∩ A) := by
      ext c
      constructor
      · intro hc
        change decode D c ∈ A at hc
        unfold decode at hc
        split at hc
        · next hv => exact ⟨_,⟨hv.choose_spec.1,hc⟩,hv.choose_spec.2⟩
        · exact (hn hc).elim
      · rintro ⟨l,⟨hl,he⟩,rfl⟩
        simpa only [mem_preimage,decode_hit hl] using he
    rw [he]
    exact hit_image ha
  by_cases he : [] ∈ E
  · exact (h Eᶜ hE.compl (not_not.mpr he)).of_compl
  · exact h E hE he

variable (L : Scheme P α M T)

def counts (u : ℝ≥0) (n : ℕ) (ν : Measure Point) (B : Tests) : ℕ := by
  classical
  exact if ∃ i, ν (testBox P α u M (L.q.pos n) B i).carrier ≠ 0 then 1 else 0

lemma counts_measurable (u : ℝ≥0) (n : ℕ) : Measurable (counts L u n) := by
  classical
  apply Measurable.of_eval
  intro B
  have he : MeasurableSet {ν : Measure Point |
      ∃ i, ν (testBox P α u M (L.q.pos n) B i).carrier ≠ 0} := by
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    exact (Measure.measurable_coe (testBox P α u M (L.q.pos n) B i).measurable)
      (measurableSet_singleton 0).compl
  exact Measurable.ite he measurable_const measurable_const

/-- A deterministic map on the initial vector and the marked measure.
The path space uses the coordinate sigma algebra. Values after T are frozen. -/
def capMap (p : State D × Measure Point) (u : ℝ≥0) :=
  evaluate L (min T u) (p.1,fun n => decode D (counts L (min T u) n p.2))

theorem capMap_measurable : Measurable (capMap L) := by
  apply Measurable.of_eval
  intro u
  exact (evaluate_measurable L (min T u)).comp (measurable_fst.prodMk
    (Measurable.of_eval fun n => (decode_measurable D).comp
      ((counts_measurable L (min T u) n).comp measurable_snd)))

theorem capMap_causal (b : State D) {ρ : Measure Point}
    (he : ν.restrict {q : Point | q.1 ∈ Ioc 0 t} = ρ.restrict {q : Point | q.1 ∈ Ioc 0 t}) :
    EqOn (capMap L (b,ν)) (capMap L (b,ρ)) (Iic t) := by
  intro u hu
  have hc (n) : counts L (min T u) n ν = counts L (min T u) n ρ := by
    funext B
    have h (i) : ν (testBox P α (min T u) M (L.q.pos n) B i).carrier =
        ρ (testBox P α (min T u) M (L.q.pos n) B i).carrier := by
      let A := testBox P α (min T u) M (L.q.pos n) B i
      have hsub : A.carrier ⊆ {q : Point | q.1 ∈ Ioc 0 t} := fun q hq =>
        ⟨hq.1.1.1,hq.1.1.2.trans ((min_le_right _ _).trans hu)⟩
      have hh := congrArg (fun η : Measure Point => η A.carrier) he
      simpa only [Measure.restrict_apply A.measurable,inter_eq_self_of_subset_left hsub] using hh
    simp only [counts,h]
  simp only [capMap,hc]

variable {L}

theorem decode_history (H : History L N) :
    ∀ᵐ ω ∂μ, ∀ u ≤ T, ∀ n, decode D (counts L u n (N.N ω)) = before u ((H n).L ω) := by
  classical
  filter_upwards [ae_all_iff.mpr fun n => (H n).good] with ω hw u hu n
  obtain ⟨R,hs,hr⟩ := hw n
  have hm := recorded_before hr (s := 0) (t := u) bot_le
  have he : hit (before u ((H n).L ω)) = counts L u n (N.N ω) := by
    funext B
    have hh := sample_hit (L.q.pos n) (sample_before hs hu) hm α B
    rw [hit_pos] at hh
    simp only [hit,counts,hh]
  rw [← he,decode_hit (recorded_strict hm).1]

theorem capMap_eq {H : History L N} (h : Reads H a X) :
    ∀ᵐ ω ∂μ, capMap L (a ω,N.N ω) = fun u => X ω (min T u) := by
  filter_upwards [h,decode_history H] with ω hw hh
  funext u
  simp only [capMap,hh _ (min_le_left T u),hw _ (min_le_left T u),observed]


theorem capMap_adapted [F.IsComplete μ] {H : History L N}
    (h : Reads H a X) (hx : Regular F a X) :
    Adapted F (fun u ω => capMap L (a ω,N.N ω) u) := by
  intro u B hB
  have hm := ((hx.adapted (min T u)).mono (F.mono (min_le_right T u)) le_rfl) hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := μ) hm
  filter_upwards [capMap_eq h] with ω hw
  simp only [mem_preimage,hw]

/-- One fixed scheme works on each original filtered space. The same map
is used for all inputs, including initial vectors without a second moment. -/
theorem cap_realization [F.IsComplete μ] (L : Scheme P α M T) (N : MarkedPRM α μ F) :
    ∃ H : History L N, ∀ a : Ω → State D, Measurable[F 0] a →
      ∃ X, LocalStrong H a X ∧ (Integrable (fun ω => ‖a ω‖^2) μ → Strong H a X) ∧
        Adapted F (fun u ω => capMap L (a ω,N.N ω) u) ∧
        (∀ᵐ ω ∂μ, capMap L (a ω,N.N ω) = fun u => X ω (min T u)) := by
  obtain ⟨H⟩ := histories L N
  refine ⟨H,?_⟩
  intro a ha
  obtain ⟨Y,hy⟩ := local_strong H ha
  by_cases hi : Integrable (fun ω => ‖a ω‖^2) μ
  · obtain ⟨X,hx⟩ := strong_exists H ha hi
    refine ⟨X,⟨hx.reg,hx.pred,hx.read,?_⟩,fun _ => hx,
      capMap_adapted hx.read hx.reg,capMap_eq hx.read⟩
    obtain ⟨V,hv,_⟩ := hy.layers
    refine ⟨V,hv,?_⟩
    filter_upwards [ae_all_iff.mpr fun k => read_agree hx.read (hv k).read] with ω hw k hk
    have hh := hw k (by simp [localStart,hk])
    exact ⟨hh,fun σ u hu => hh (mem_Iic.mpr ((cut_le _ _).trans hu))⟩
  · exact ⟨Y,hy,fun h => (hi h).elim,capMap_adapted hy.read hy.reg,capMap_eq hy.read⟩

theorem capMap_order [F.IsComplete μ] (L : Scheme P α M T) (N : MarkedPRM α μ F)
    {b : Ω → State D} (ha : Measurable[F 0] a) (hb : Measurable[F 0] b) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ u, capMap L (a ω,N.N ω) u ≤ capMap L (b ω,N.N ω) u ∧
      (0 ≤ a ω → 0 ≤ capMap L (a ω,N.N ω) u) := by
  obtain ⟨H,h⟩ := cap_realization L N
  obtain ⟨X,hx,_,_,he⟩ := h a ha
  obtain ⟨Y,hy,_,_,hf⟩ := h b hb
  filter_upwards [he,hf,local_order hx hy] with ω hw hg ho hab u
  rw [hw,hg]
  exact ho hab _ (min_le_left _ _)


end Unified.Theory11
