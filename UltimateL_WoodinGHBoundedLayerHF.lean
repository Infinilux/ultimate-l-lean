import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Rank
import UltimateL_WoodinGHBoundedLayerBoundary

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


include Z in
/-- Below ω+2 the full predecessor rank in a genuine limit stage is
absolute, without inclusion between the two layers. Every subset of
Vω is in the stage because *all* the true reals are there. -/
theorem gh_layer_true_previous
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (pp : V_d J τ P) (xu : M.mem X U) (rank : Vr_d U α X) :
    M.mem P U ∧ ∀ y, M.mem y U → (M.mem y X ↔ M.MemberSubset y P) := by
  have tu := ja_transitive_l S P₀ tr up.2
  obtain ⟨Q,qx,rq,read⟩ := gh_pack_previous Z tu (plain_jensen_limit_rud Z lim up) xu rank st
  obtain ⟨V,vv⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  have pu : M.MemberSubset P U := fun y yp =>
    gh_hf_powers Z real lim tr up wb ru vv ((ZF.v_successor_l J Z vv pp sw y).mp yp)
  have eq := vr_agree_l Z tu (tu X xu Q qx) pp pu rq
  exact eq ▸ (show M.mem Q U ∧ ∀ y, M.mem y U → (M.mem y X ↔ M.MemberSubset y Q)
    from ⟨tu X xu Q qx,read⟩)

include Z in
/-- An arbitrary fixed numbering of finite words on ω belongs to
every such stage: the words and each pair of its graph are HF. -/
theorem gh_layer_word_tables
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (vv : V_d J w V) (space : Fseq_space_d J w w T) (num : Gs_index_d w T E) :
    M.mem V U ∧ M.mem T U ∧ M.mem E U := by
  have hw := real.1
  have lw := hw.isLimitOrdinal K
  have wv := ZF.v_ordinal_subset_l J Z vv
  have rv := rd_v_limit_closed_l Z lw vv
  have tv : M.MemberSubset T V := by
    intro s st
    obtain ⟨n,nw,fn⟩ := (space s).mp st
    exact rd_finite_seq_mem_l Z hw rv (wv n nw) nw (fn.mono_target_l J wv)
  have ev : M.MemberSubset E V := by
    intro p pe
    obtain ⟨s,st,k,kw,pair⟩ := num.1.1 p pe
    exact ZF.v_kpair_mem_l Z lw vv (tv s st) (wv k kw) pair
  have inside {Y} (sub : M.MemberSubset Y V) := gh_hf_powers Z real lim tr up wb ru vv sub
  exact ⟨inside (fun _ => id),inside tv,inside ev⟩

include Z in
set_option maxHeartbeats 1700000 in
/-- The same HF labelling works in unrelated limit stages. This
version fixes all parameters before choosing a stage and records the
exact reading of every edge, not just abstract surjectivity. -/
theorem gh_layer_hf_read
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (pu : M.mem P U) (vv : V_d J w V) (space : Fseq_space_d J w w T)
    (num : Gs_index_d w T E) (ow : M.mem o w) :
    ∃ G, M.mem G U ∧ ∀ r y, Rd_entry_d r y G ↔
      M.mem r R ∧ M.mem y P ∧ GhSpillHf (M:=M) w T E V o V r y := by
  have wu := ja_ordinal_subset_l P₀ tr lim.1 up.2 w wb
  have ou := ja_transitive_l S P₀ tr up.2 w wu o ow
  obtain ⟨vu,tu,eu⟩ := gh_layer_word_tables Z real lim wb tr up ru vv space num
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ ghSpillHf_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ gh_spill_hf_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,T,E,V,o,V].get i,fun _ => w⟩
  have params : ∀ i, M.mem (ρ.bound i) U :=
    Fin.cases wu (Fin.cases tu (Fin.cases eu (Fin.cases vu (Fin.cases ou
      (Fin.cases vu (fun i => i.elim0))))))
  obtain ⟨G,gu,read⟩ := gh_sliding_relation Z lim tr up φ ρ ru pu params
  refine ⟨G,gu,fun r y => ?_⟩
  rw [read]
  simp only [φ,schema_eval,ghSpillHf_sat_l Z.1]
  rfl


/-- Two edge-identical single-valued real charts, localized separately.
We never assume a simultaneous enumeration in either layer. -/
def GhLayerCharts (R P U U₁ G G₁ : M.Domain) : Prop :=
  M.mem G U ∧ M.mem G₁ U₁ ∧ (∀ r y, Rd_entry_d r y G ↔ Rd_entry_d r y G₁) ∧
    (∀ y, M.mem y P → ∃ r, M.mem r R ∧ Rd_entry_d r y G) ∧
    (∀ r u v, Rd_entry_d r u G → Rd_entry_d r v G → u=v)

include Z in
set_option maxHeartbeats 2300000 in
theorem gh_layer_hf_charts
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (lim₁ : M.IsLimitOrdinal β₁) (wb₁ : M.mem w β₁)
    (tr₁ : M.TransitiveSet S₁) (up₁ : Ja_d S₁ β₁ U₁) (ru₁ : M.mem R U₁)
    (sw : M.SuccessorOf τ w) (pp : V_d J τ P) (pu : M.mem P U) (pu₁ : M.mem P U₁) :
    ∃ G G₁, GhLayerCharts (M:=M) R P U U₁ G G₁ := by
  have hw := real.1
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨d,suc,dw⟩ := hw.1.2 o ow
  have ne : o ≠ d := by
    rintro rfl
    exact KP.mem_irrefl_d K o suc.predecessor_mem
  obtain ⟨V,rank⟩ := ZF.v_exists_l J Z (hw.isOrdinal K)
  have wv := ZF.v_ordinal_subset_l J Z rank
  have rv := rd_v_limit_closed_l Z (hw.isLimitOrdinal K) rank
  have power := ZF.v_successor_l J Z rank pp sw
  obtain ⟨T,space⟩ := ZF.fseq_space_exists_l J Z hw w
  obtain ⟨E,index⟩ := gs_number_exists_l J Z hw space
  have num := (gs_index_iff_l K).mpr index.function
  obtain ⟨G,gu,law⟩ := gh_layer_hf_read Z real lim wb tr up ru pu rank space num ow
  obtain ⟨G₁,gu₁,law₁⟩ := gh_layer_hf_read Z real lim₁ wb₁ tr₁ up₁ ru₁ pu₁ rank space num ow
  refine ⟨G,G₁,gu,gu₁,fun r y => (law r y).trans (law₁ r y).symm,?_,?_⟩
  · intro Y yp
    obtainₛ A,mark := ⟪k ∈ w | ∃ x ∈ Y, GhHfLabel(w,T,E,V,o,x,k)⟫
    obtain ⟨r,rf,bits⟩ := gh_hf_bits Z ow dw ne w A
    have rr := (real.2 r).mpr rf
    refine ⟨r,rr,(law r Y).mpr ⟨rr,yp,?_⟩⟩
    intro x xv
    constructor
    · intro xy
      obtain ⟨k,kw,hx⟩ := gh_hf_cover Z hw space num ow dw ne rank rv (wv o ow) xv
      exact ⟨k,kw,(bits k kw).mp ((mark k).mpr ⟨kw,x,xy,hx⟩),hx⟩
    · rintro ⟨k,kw,ko,hx⟩
      obtain ⟨_,y,yy,hy⟩ := (mark k).mp ((bits k kw).mpr ko)
      exact gh_hf_unique Z hw num hy hx ▸ yy
  · intro r u v ur vr
    obtain ⟨_,up',hu⟩ := (law r u).mp ur
    obtain ⟨_,vp,hv⟩ := (law r v).mp vr
    apply Z.1.eq_of_same_members
    intro x
    exact ⟨fun xu => (hv x ((power u).mp up' x xu)).mpr ((hu x ((power u).mp up' x xu)).mp xu),
      fun xv => (hu x ((power v).mp vp x xv)).mpr ((hv x ((power v).mp vp x xv)).mp xv)⟩

#print axioms gh_layer_hf_charts
#print axioms gh_layer_true_previous
#print axioms gh_layer_word_tables
#print axioms gh_layer_hf_read
end UltimateL.Intro.RankMarker
