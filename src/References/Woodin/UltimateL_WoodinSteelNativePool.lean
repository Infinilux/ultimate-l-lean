import UltimateL_WoodinSteelPointwisePool
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingPool

/-! # The native complete rows of the ambient numbered pool

The copied measures in the ambient catalog need not measure all ambient
subsets. Instead descend the old row to the source of the rank embedding,
then transport the row elementarily to its actual native target. The two
operations have different hypotheses: the former uses fullness, the
latter elementarity. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u v z
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
/-- An ambient certificate that the *very same set* is a complete
measure descends through a member-full inclusion. The ambient filter
is not pulled back by restricting its carrier or changing its support. -/
theorem native_ed_complete_of_outer {κ D U : M.Domain}
    (h : Ed_complete_d (e.map κ) (e.map D) (e.map U)) :
    Ed_complete_d κ D U := by
  intro μ mk f ff
  obtain ⟨r,ru,rh⟩ := h (e.map μ) (e.mem.mpr mk) (e.map f)
    ((rq_fn_image_l Z W e.map e.inj e.full μ U f).mp ff)
  obtain ⟨a,au,rfl⟩ := (e.full U r).mp ru
  have test (x : M.Domain) : Ed_all_d (e.map μ) (e.map U) (e.map f) (e.map x) ↔ Ed_all_d μ U f x := by
    constructor
    · intro up i im s su entry
      have en := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1 i s f).mp entry
      exact e.mem.mp (up (e.map i) (e.mem.mpr im) (e.map s) (e.mem.mpr su) en)
    · intro down i im s su en
      obtain ⟨i,il,rfl⟩ := (e.full μ i).mp im
      obtain ⟨s,sl,rfl⟩ := (e.full U s).mp su
      exact e.mem.mpr (down i il s sl
        ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1 i s f).mpr en))
  exact ⟨a,au,fun x => e.mem.symm.trans ((rh (e.map x)).trans (and_congr e.mem (test x)))⟩

include Z W in
/-- Both models use their own full powerset operation. The proof only
tests a subset and its actual relative complement supplied by the inner
model, so the larger powerset does not have to be in the range. -/
theorem native_maximal_of_outer {D U : M.Domain}
    (h : FilterZF.Maximal_d (ℳ:=N) (e.map D) (e.map U)) :
    FilterZF.Maximal_d (ℳ:=M) D U := by
  have subset {a b : M.Domain} := image_subset_iff_l e.map e.inj e.full (a:=a) (b:=b)
  have filter : FilterZF.IsFilter_d (ℳ:=M) D U := by
    refine ⟨fun a au => subset.mp (h.1.1 (e.map a) (e.mem.mpr au)),e.mem.mp h.1.2.1,?_,?_⟩
    · intro a b au ab bd
      exact e.mem.mp (h.1.2.2.1 (e.map a) (e.map b) (e.mem.mpr au) (subset.mpr ab) (subset.mpr bd))
    · intro a b au bu
      obtain ⟨r,ru,ra,rb⟩ := h.1.2.2.2 (e.map a) (e.map b) (e.mem.mpr au) (e.mem.mpr bu)
      obtain ⟨r,ru₀,rfl⟩ := (e.full U r).mp ru
      exact ⟨r,ru₀,subset.mp ra,subset.mp rb⟩
  have proper : FilterZF.Proper_d (ℳ:=M) U := by
    intro a au
    obtain ⟨x,xa⟩ := h.2.1 (e.map a) (e.mem.mpr au)
    obtain ⟨x,xa,_⟩ := (e.full a x).mp xa
    exact ⟨x,xa⟩
  refine FilterZF.maximal_of_decides_d (ZF.modelsKP Z) filter proper ?_
  intro a b ad comp
  have comp' x : N.mem x (e.map b) ↔ N.mem x (e.map D) ∧ ¬ N.mem x (e.map a) := by
    constructor
    · intro xb
      obtain ⟨x,xb₀,rfl⟩ := (e.full b x).mp xb
      exact ⟨e.mem.mpr ((comp x).mp xb₀).1,fun h => ((comp x).mp xb₀).2 (e.mem.mp h)⟩
    · rintro ⟨xd,xa⟩
      obtain ⟨x,xd₀,rfl⟩ := (e.full D x).mp xd
      exact e.mem.mpr ((comp x).mpr ⟨xd₀,fun a => xa (e.mem.mpr a)⟩)
  obtain ⟨p,pow⟩ := ZF.exists_powerSet W (e.map D)
  exact (FilterZF.maximal_decides_d (ZF.modelsKP W) pow h (subset.mpr ad) comp').elim
    (fun a => Or.inl (e.mem.mp a)) (fun b => Or.inr (e.mem.mp b))

include Z W in
/-- Every old row's *actual* support is already present in the inner
model: construct its own finite word space, then identify the carrier
in the outer model by fullness and omega. -/
theorem native_pool_rows_of_outer {w κ U : M.Domain}
    (hw : M.IsOmega w) (pool : Rq_complete_pool_d (e.map w) (e.map κ) (e.map κ) (e.map U)) :
    Rq_complete_pool_d w κ κ U := by
  intro m mm
  obtain ⟨n,D,nw,words,ultra,complete⟩ := pool (e.map m) (e.mem.mpr mm)
  obtain ⟨n,nw₀,rfl⟩ := (e.full w n).mp nw
  obtain ⟨X,fn⟩ := ZF.exists_functionSpace Z I n κ
  have words' := (rq_words_l Z).mpr fn
  have hw' := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  have actual := rq_words_image_l Z W e.map e.inj e.full hw hw' nw₀ words'
  obtain rfl := W.1.eq_of_same_members D (e.map X) fun t => (words t).trans (actual t).symm
  exact ⟨n,X,nw₀,words',native_maximal_of_outer Z W e ultra,native_ed_complete_of_outer Z W e complete⟩

section Elementary
variable {D : Structure.{z}} (ZD : D.Models ZF) {j : M.Domain → D.Domain}

private set_predicate NativeRows / nativeRows_m (w κ U) in M using Z,Z.1 satisfies nativeRows_sat_l :=
  ⟪∀ m ∈ U, ∃ n ∈ w, ∃ X, Rq_words_d(n,κ,X) ∧
    FilterZF.maximal_sat_d(X,m) ∧ Ed_complete_d(κ,X,m)⟫

include Z ZD in
/-- Inside the native target, (j(U)) has complete rows. This does not
replace the ambient pointwise index set by (j(U)); it certifies each
of the specific rows selected by the pointwise copy. -/
theorem elementary_native_pool_rows {w κ U : M.Domain} (el : Elementary j)
    (rows : Rq_complete_pool_d w κ κ U) :
    Rq_complete_pool_d (j w) (j κ) (j κ) (j U) := by
  let r : Env M 3 := ⟨fun n => [w,κ,U].get n,fun _ => w⟩
  have sat : NativeRows (M:=M) w κ U := by
    intro m hm
    obtain ⟨n,X,nw,rest⟩ := rows m hm
    exact ⟨n,nw,X,rest⟩
  have raw := (nativeRows_sat_l Z r (.bound 0) (.bound 1) (.bound 2)).mpr sat
  have out := (nativeRows_sat_l ZD (image_env_l j r) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (nativeRows_m_freeClosed _ _ _ rfl rfl rfl) r).mp raw)
  intro m hm
  obtain ⟨n,nw,X,rest⟩ := out m hm
  exact ⟨n,X,nw,rest⟩

include Z W ZD in
/-- Composition of the two distinct maps in Steel 3.5. Only the
pointwise image of a supplied row is used in the conclusion. -/
theorem native_copied_complete_measure {w κ U m : M.Domain}
    (hw : M.IsOmega w) (el : Elementary j) (member : M.mem m U)
    (old : CompletePool (M:=N) (e.map w) (e.map κ) (e.map U)) :
    ∃ n X, D.mem n (j w) ∧ Rq_words_d n (j κ) X ∧
      FilterZF.Maximal_d (ℳ:=D) X (j m) ∧ Ed_complete_d (j κ) X (j m) := by
  let r : Env M 2 := ⟨Fin.cases U (fun _ => m),fun _ => U⟩
  have raw : Formula.satisfies r (.mem (.bound 1) (.bound 0)) :=
    (Formula.satisfies_mem_iff r (.bound 1) (.bound 0)).mpr member
  have image : D.mem (j m) (j U) :=
    (Formula.satisfies_mem_iff (image_env_l j r) (.bound 1) (.bound 0)).mp
      ((el (.mem (.bound 1) (.bound 0)) (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]) r).mp raw)
  exact elementary_native_pool_rows Z ZD el (native_pool_rows_of_outer Z W e hw
    (fun a ha => (old a).mp ha)) (j m) image

end Elementary

include Z W in
/-- A numbered old pool row gives an actual native ordinal chart before
the probe is chosen. Every sufficiently small native generic computes
the same height and the same labels on all checked old representatives.
The measure need not extend on *ambient* subsets. -/
theorem steel_native_row_quotient_after_probe
    {D : Structure.{z}} (CD : D.Models ZFC) {j : M.Domain → D.Domain}
    {w κ U m : M.Domain} (hw : M.IsOmega w) (el : Elementary j)
    (member : M.mem m U) (old : CompletePool (M:=N) (e.map w) (e.map κ) (e.map U))
    (num : D.IsOmega (j w)) (large : D.mem (j w) (j κ))
    {θ : D.Domain} (ord : D.IsOrdinal θ) (inh : ∃ x, D.mem x θ) :
    let ZD := ZFC.models_zf_l CD
    let K := kp_pair_l (ZF.modelsKP ZD)
    ∃ n X A δ q, D.mem n (j w) ∧ Rq_words_d n (j κ) X ∧
      Rq_ordinal_quotient_d ZD X θ (j m) A δ q ∧
      ∀ {P R h} (O : Cond_order_d D P R P) (gen : Generic_d D P R P h),
        let XH := extension_l D ZD P R P h
        let W := preserves_zf_l O ZD gen
        ∀ (a : FullMap D XH), (∀ x, Gval_d D P R P h x (a.map x)) →
        ∀ μ, D.mem μ (j κ) → D.CardinalLessOrEqual K P μ →
        ∃ V A' q', FilterZF.Maximal_d (ℳ:=XH) (a.map X) V ∧
          Ed_complete_d (a.map (j κ)) (a.map X) V ∧
          Rq_ordinal_quotient_d W (a.map X) (a.map θ) V A' (a.map δ) q' ∧
          (∀ f d, Rd_entry_d f d q ↔ Rd_entry_d (a.map f) (a.map d) q') := by
  let ZD := ZFC.models_zf_l CD
  let K := kp_pair_l (ZF.modelsKP ZD)
  obtain ⟨n,X,nw,words,ultra,complete⟩ := native_copied_complete_measure Z W e ZD hw el member old
  obtain ⟨A,δ,q,chart⟩ := rq_ordinal_quotient_l ZD num (ZFC.dc_l K CD num)
    ord inh ultra (ed_countable_l large ultra.2.1 complete)
  refine ⟨n,X,A,δ,q,nw,words,chart,?_⟩
  intro P R h O gen
  dsimp only
  intro a ga μ mk size
  obtain ⟨p,hp⟩ := gen.inhabited
  obtain ⟨e',ck,_,_⟩ := check_map_l O ZD gen hp
  have value x : e' x = a.map x := (gval_check_map_l O ZD gen hp e' ck x (a.map x)).mp (ga x)
  have names x t (ct : Check_d D p x t) : Qval_d D P R P h t (a.map x) := value x ▸ ck x t ct
  obtain ⟨u,small⟩ := size
  obtain ⟨v,B,r,ultra',complete',_,chart',eq⟩ :=
    rq_forcing_quotient_l CD O gen hp a.inj a.full names mk small ultra complete chart
  exact ⟨v,B,r,ultra',complete',chart',eq⟩

#print axioms steel_native_row_quotient_after_probe
#print axioms native_ed_complete_of_outer
#print axioms native_maximal_of_outer
#print axioms native_pool_rows_of_outer
#print axioms native_copied_complete_measure
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
