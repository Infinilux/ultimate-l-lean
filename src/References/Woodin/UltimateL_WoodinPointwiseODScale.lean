import UltimateL_WoodinOrdinalFamilyScale
import YesMetaZFC.SetTheory.InnerModel.OD.Order

/-! # Collecting pointwise OD positive trees without a family premise

Suppose each point of an OD real set lies on some sound ordinal tree
which is OD in this same model. The local trees need not be supplied
uniformly. Bound the least ordinal definition codes of the entire
set of sound trees, and use those codes as tags. Nothing here says
that a local tree exists for a general HC witness (Steel §7.8), or
that the tree is OD in the ambient model when it is only locally OD
in a separate L(A,ℝ).
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Relative
open UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

section Syntax
variable (J : kpair_convention_l.Interpretation M)
private set_predicate SoundODTree_d / soundODTree_m (w κ U T) in M using Z.1, J :=
  ⟪Od_d(T) ∧ ∃ Q F, Formula.satisfies_isCartesianProduct_iff(Q,w,κ) ∧ fseq_space_sat_l(w,Q,F) ∧
    Tree_d(F,T) ∧ ∀ x, Tp_projection_d(w,w,Q,F,T,x) → x ∈ U⟫

private set_predicate PointwiseTreeCodes_d / pointwiseTreeCodes_m (w κ Λ U H) in M using Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(H) ∧
    ∀ i T, rd_entry0_sat_l(i,T,H) ↔ i ∈ Λ ∧ SoundODTree_d(w,κ,U,T) ∧ Od_min_d(i,T)⟫
end Syntax

include Z in
private theorem sound_tree_read {w κ U T Q F : M.Domain}
    (pair : M.IsCartesianProduct I Q w κ) (fs : Fseq_space_d I w Q F) :
    SoundODTree_d I w κ U T ↔ Od_d (M:=M) T ∧ Tree_d F T ∧
      ∀ x, Tp_projection_d I w w Q F T x → M.mem x U := by
  refine ⟨?_,?_⟩
  · rintro ⟨od,Q',F',p',f',t',h'⟩
    obtain rfl : Q' = Q := Z.1.eq_of_same_members _ _ (fun a => (p' a).trans (pair a).symm)
    obtain rfl : F' = F := Z.1.eq_of_same_members _ _ (fun a => (f' a).trans (fs a).symm)
    exact ⟨od,t',h'⟩
  · rintro ⟨od,tree,h⟩
    exact ⟨od,Q,F,pair,fs,tree,h⟩

include Z in
private theorem enlarge_tree_alphabet {w κ Λ Q Y F G T : M.Domain} (hw : M.IsOmega w)
    (sub : M.MemberSubset κ Λ) (p : M.IsCartesianProduct I Q w κ)
    (q : M.IsCartesianProduct I Y w Λ)
    (fs : Fseq_space_d I w Q F) (gs : Fseq_space_d I w Y G) (tree : Tree_d F T) :
    Tree_d G T ∧ ∀ x, Tp_projection_d I w w Y G T x ↔ Tp_projection_d I w w Q F T x := by
  have xy : M.MemberSubset Q Y := fun a ha => (q a).mpr (by
    obtain ⟨i,iw,j,jk,pair⟩ := (p a).mp ha
    exact ⟨i,iw,j,sub j jk,pair⟩)
  have fg := ds_nodes_mono_l I xy fs gs
  have move {s n} (sf : M.IsSetFunctionFromTo I s n Q) : M.IsSetFunctionFromTo I s n Y :=
    ⟨sf.1,sf.2.1,fun i hi => (sf.2.2 i hi).imp fun a h => ⟨xy a h.1,h.2⟩⟩
  have into {s t n m} (sf : M.IsSetFunctionFromTo I s n Y) (tf : M.IsSetFunctionFromTo I t m Q)
      (st : M.MemberSubset s t) : M.IsSetFunctionFromTo I s n Q := by
    refine ⟨sf.1,sf.2.1,fun i hi => (sf.2.2 i hi).imp fun a h => ⟨?_,h.2⟩⟩
    obtain ⟨k,pr,ks⟩ := h.2
    exact tf.output_mem_of_pairMember ⟨k,pr,st k ks⟩
  refine ⟨⟨fun s st => fg s (tree.1 s st),fun t tt s sg st => ?_⟩,fun x => ⟨?_,?_⟩⟩
  · obtain ⟨n,nw,sf⟩ := (gs s).mp sg
    obtain ⟨m,_,tf⟩ := (fs t).mp (tree.1 t tt)
    exact tree.2 t tt s ((fs s).mpr ⟨n,nw,into sf tf st⟩) st
  · rintro ⟨b,bf,bt,l⟩
    have bound {i a} (ia : Rd_entry_d i a b) : M.mem a Q := by
      obtain ⟨n,suc,nw⟩ := hw.1.2 i (bf.input_mem_of_pairMember ia)
      obtain ⟨t,tf,rt,_⟩ := ds_prefix_l I Z hw bf nw
      have tb := (ds_restrict_iff_l I tf bf.1).mp rt
      have tt := bt t ((gs t).mpr ⟨n,nw,tf⟩) tb
      obtain ⟨m,_,ft⟩ := (fs t).mp (tree.1 t tt)
      exact ft.output_mem_of_pairMember ((rt.2 i a).mpr ⟨suc.predecessor_mem,ia⟩)
    refine ⟨b,⟨bf.1,bf.2.1,fun i iw => (bf.2.2 i iw).imp fun a h => ⟨bound h.2,h.2⟩⟩,?_,l⟩
    exact fun t tf tb => bt t (fg t tf) tb
  · rintro ⟨b,bf,bt,l⟩
    refine ⟨b,move bf,?_,l⟩
    intro t tg tb
    obtain ⟨n,nw,tf⟩ := (gs t).mp tg
    exact bt t ((fs t).mpr ⟨n,nw,into tf bf tb⟩) tb

set_option maxHeartbeats 580000 in
include Z in
/-- Pointwise OD sound trees in the same model yield one ordinary tree
for the exact union. The covered set itself need not be OD. If it is
OD, the actual construction yields an OD union tree. -/
theorem tree_from_pointwise_same_model_od_trees {w κ U Q F : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ)
    (pair : M.IsCartesianProduct I Q w κ) (fs : Fseq_space_d I w Q F)
    (cover : ∀ x, M.mem x U → ∃ T, Od_d (M:=M) T ∧ Tree_d F T ∧
      (∀ y, Tp_projection_d I w w Q F T y → M.mem y U) ∧
      Tp_projection_d I w w Q F T x) :
    ∃ θ A H T, M.IsOrdinal θ ∧ M.IsCartesianProduct I A w θ ∧
      Fseq_space_d I w A H ∧ Tree_d H T ∧
      (Od_d (M:=M) U → Od_d (M:=M) T) ∧
      ∀ x, M.mem x U ↔ Tp_projection_d I w w A H T x := by
  obtainₛ P, pow := ⟪𝒫(F)⟫
  obtainₛ old, old' := ⟪T ∈ P | SoundODTree_d(w,κ,U,T)⟫ using I
  have oldread T : M.mem T old ↔ SoundODTree_d I w κ U T :=
    (old' T).trans ⟨And.right,fun h => ⟨(pow T).mpr ((sound_tree_read Z pair fs).mp h).2.1.1,h⟩⟩
  obtainₛ C, code := ⟪T ∈ old ↦ i | Od_min_d(i,T)⟫ using I
  case total => exact fun T t => od_min_exists_l I Z ((sound_tree_read Z pair fs).mp ((oldread T).mp t)).1
  case unique => exact fun _ _ _ _ => od_min_unique_l I Z
  obtainₛ σ, union := ⟪⋃C⟫
  have os : M.IsOrdinal σ := Structure.IsOrdinal.of_union K union
    (fun i ic => by
      obtain ⟨T,_,di⟩ := (code i).mp ic
      exact od_eval_ordinal_l I Z di.1)
  obtain ⟨β,oβ,succ⟩ := KP.ordinal_successor_l K os
  have inside i (ic : M.mem i C) : M.mem i β := by
    apply (succ i).mpr
    obtain ⟨T,_,di⟩ := (code i).mp ic
    have oi := od_eval_ordinal_l I Z di.1
    have is : M.MemberSubset i σ := fun z zz => (union z).mpr ⟨i,ic,zz⟩
    rcases ordinal_subset_cases_l K oi os is with eq | lt
    · exact .inr (fun z => by rw [eq])
    · exact .inl lt
  obtain ⟨Λ,oΛ,sκ,sβ⟩ : ∃ Λ, M.IsOrdinal Λ ∧ M.MemberSubset κ Λ ∧ M.MemberSubset β Λ := by
    rcases KP.ordinal_trichotomy_l K oκ oβ with rfl | kb | bk
    · exact ⟨κ,oκ,fun _ => id,fun _ => id⟩
    · exact ⟨β,oβ,oβ.transitive.memberSubset kb,fun _ => id⟩
    · exact ⟨κ,oκ,fun _ => id,oκ.transitive.memberSubset bk⟩
  obtainₛ B, bp := ⟪Λ × old⟫ using I
  obtainₛ H, hm := ⟪p ∈ B | ∃ i T, kpair0_sat_l(p,i,T) ∧ Od_min_d(i,T)⟫ using I
  have rel : M.IsSetRelation I H := fun p ph => by
    obtain ⟨i,T,pi,_⟩ := ((hm p).mp ph).2
    exact ⟨i,T,pi⟩
  have graph i T : Rd_entry_d i T H ↔ M.mem i Λ ∧ SoundODTree_d I w κ U T ∧ Od_min_d I i T := by
    constructor
    · rintro ⟨p,pi,ph⟩
      obtain ⟨pb,j,S,pj,small⟩ := (hm p).mp ph
      obtain ⟨a,al,t,told,tcode⟩ := (bp p).mp pb
      obtain ⟨ji,st⟩ := kpair_injective_l M pj pi
      obtain ⟨ai,tt⟩ := kpair_injective_l M tcode pi
      exact ⟨ai ▸ al,(oldread T).mp (tt ▸ told),st ▸ ji ▸ small⟩
    · rintro ⟨il,tt,small⟩
      obtain ⟨p,pi⟩ := I.total i T
      exact ⟨p,pi,(hm p).mpr ⟨(bp p).mpr ⟨i,il,T,(oldread T).mpr tt,pi⟩,i,T,pi,small⟩⟩
  have fn : M.IsSetFunction I H := ⟨rel,fun i T S iT iS =>
    od_min_injective_l I Z ((graph i T).mp iT).2.2 ((graph i S).mp iS).2.2⟩
  let φ : UnarySchema 4 := ⟨closedₛ pointwiseTreeCodes_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,κ,Λ,U].get i,fun _ => w⟩
  have desc G : φ.denote ρ G ↔ PointwiseTreeCodes_d I w κ Λ U G := by
    simp only [φ,schema_read,pointwiseTreeCodes_sat_l Z I Z]
    rfl
  have odH (odU : Od_d (M:=M) U) : Od_d (M:=M) H := by
    refine (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp (ob_closed_l Z w φ ρ
      (Fin.cases (ob_ordinal_l Z w (hw.isOrdinal K)) (Fin.cases (ob_ordinal_l Z w oκ)
        (Fin.cases (ob_ordinal_l Z w oΛ) (Fin.cases (ob_of_od_l Z w odU) (fun i => i.elim0))))) ?_)
    intro G
    refine (desc G).trans ⟨?_,?_⟩
    · rintro ⟨gr,rd⟩
      exact gr.eq_of_pairMember_iff Z.1 rel (fun i T => (rd i T).trans (graph i T).symm)
    · rintro rfl
      exact ⟨rel,graph⟩
  obtain ⟨Y,py⟩ := ZF.exists_cartesianProduct Z I w Λ
  obtain ⟨F',fy⟩ := ZF.fseq_space_exists_l I Z hw Y
  have oldtree {i T} (it : Rd_entry_d i T H) :=
    ((sound_tree_read Z pair fs).mp ((graph i T).mp it).2.1).2.1
  have lifted {i T} (it : Rd_entry_d i T H) :=
    enlarge_tree_alphabet Z hw sκ pair py fs fy (oldtree it)
  obtain ⟨θ,A,F'',W,oθ,target,space,tree,od,read⟩ :=
    ordinal_tree_from_ordinal_tree_family Z hw oΛ py fy fn
      (fun i T it => ((graph i T).mp it).1) (fun i T it => (lifted it).1)
  refine ⟨θ,A,F'',W,oθ,target,space,tree,fun odU => od (odH odU),fun x => ((read x).trans ?_).symm⟩
  constructor
  · rintro ⟨i,T,it,px⟩
    exact ((sound_tree_read Z pair fs).mp ((graph i T).mp it).2.1).2.2 x ((lifted it).2 x |>.mp px)
  · intro xu
    obtain ⟨T,od,tree,sound,hit⟩ := cover x xu
    have t := (sound_tree_read Z pair fs).mpr ⟨od,tree,sound⟩
    obtain ⟨i,min⟩ := od_min_exists_l I Z od
    have ic := (code i).mpr ⟨T,(oldread T).mpr t,min⟩
    have it := (graph i T).mpr ⟨sβ i (inside i ic),t,min⟩
    exact ⟨i,T,it,((lifted it).2 x).mpr hit⟩

set_option maxHeartbeats 400000 in
include Z in
/-- An OD real set covered pointwise by individually OD sound trees
has one native OD norm-vector graph under the single common alphabet
bound. The OD family, its ordinal index bound, and the padded common
alphabet are constructed; none is an input. -/
theorem od_norms_from_pointwise_same_model_od_trees {w κ U Q F : M.Domain}
    (hw : M.IsOmega w) (oκ : M.IsOrdinal κ) (odU : Od_d (M:=M) U)
    (pair : M.IsCartesianProduct I Q w κ) (fs : Fseq_space_d I w Q F)
    (cover : ∀ x, M.mem x U → ∃ T, Od_d (M:=M) T ∧ Tree_d F T ∧
      (∀ y, Tp_projection_d I w w Q F T y → M.mem y U) ∧
      Tp_projection_d I w w Q F T x) :
    ∃ η G, M.IsOrdinal η ∧ M.IsSetRelation I G ∧ Od_d (M:=M) G ∧
      (∀ x, M.mem x U ↔ ∃ h, Rd_entry_d x h G) ∧
      (∀ x h, Rd_entry_d x h G → Fn0_d w w x ∧ Fn0_d w η h) ∧
      ScaleCoordinateLimit w η U G := by
  obtain ⟨η,A,H,T,oη,pa,sp,_,od,read⟩ :=
    tree_from_pointwise_same_model_od_trees Z hw oκ pair fs cover
  obtain ⟨V,G,gr,god,memV,dom,typed,lim⟩ :=
    od_leftmost_norms_for_ordinal_tree Z hw oη pa sp (od odU)
  have eq : V = U := Z.1.eq_of_same_members _ _ fun x => (memV x).trans (read x).symm
  exact ⟨η,G,oη,gr,god,eq ▸ dom,typed,eq ▸ lim⟩

private set_predicate PointwiseAlphabet_d / pointwiseAlphabet_m (w U x κ) in M using Z, Z.1, K, I :=
  ⟪KP.ord0_sat_l(κ) ∧ ∃ Q F T,
    Formula.satisfies_isCartesianProduct_iff(Q,w,κ) ∧ fseq_space_sat_l(w,Q,F) ∧
    Od_d(T) ∧ Tree_d(F,T) ∧ (∀ y, Tp_projection_d(w,w,Q,F,T,y) → y ∈ U) ∧
    Tp_projection_d(w,w,Q,F,T,x)⟫

include Z in
/-- No common alphabet bound is needed, and no ordinal definition
of U is assumed. Unique Replacement bounds the least usable alphabet
at each point without choosing a single family of witnesses. -/
theorem tree_from_unbounded_pointwise_same_model_od_trees {w U : M.Domain}
    (hw : M.IsOmega w)
    (cover : ∀ x, M.mem x U → ∃ κ Q F T : M.Domain,
      M.IsOrdinal κ ∧ M.IsCartesianProduct I Q w κ ∧ Fseq_space_d I w Q F ∧
      Od_d (M:=M) T ∧ Tree_d F T ∧
      (∀ y, Tp_projection_d I w w Q F T y → M.mem y U) ∧ Tp_projection_d I w w Q F T x) :
    ∃ θ A H T, M.IsOrdinal θ ∧ M.IsCartesianProduct I A w θ ∧
      Fseq_space_d I w A H ∧ Tree_d H T ∧
      (Od_d (M:=M) U → Od_d (M:=M) T) ∧
      ∀ x, M.mem x U ↔ Tp_projection_d I w w A H T x := by
  let φ : UnarySchema 3 := ⟨closedₛ pointwiseAlphabet_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ (x : M.Domain) : Env M 3 := ⟨fun i => [w,U,x].get i,fun _ => w⟩
  have read x a : φ.denote (ρ x) a ↔ PointwiseAlphabet_d Z w U x a := by
    simp only [φ,schema_read,pointwiseAlphabet_sat_l Z]
    rfl
  obtainₛ C, codes := ⟪x ∈ U ↦ a | PointwiseAlphabet_d(w,U,x,a) ∧
    (∀ b ∈ a, ¬ PointwiseAlphabet_d(w,U,x,b))⟫ using I
  case total =>
    intro x xu
    obtain ⟨κ,Q,F,T,oκ,p,f,od,tr,so,hx⟩ := cover x xu
    obtain ⟨a,_,ha,least⟩ := ZF.ordinal_min_l Z φ (ρ x) oκ ((read x κ).mpr ⟨oκ,Q,F,T,p,f,od,tr,so,hx⟩)
    exact ⟨a,(read x a).mp ha,fun b ba hb => least b ba ((read x b).mpr hb)⟩
  case unique =>
    rintro x _ a b ⟨ha,al⟩ ⟨hb,bl⟩
    rcases KP.ordinal_trichotomy_l K ha.1 hb.1 with eq | ab | ba
    · exact eq
    · exact (bl a ab ha).elim
    · exact (al b ba hb).elim
  obtainₛ Λ, join := ⟪⋃C⟫
  have oΛ : M.IsOrdinal Λ := Structure.IsOrdinal.of_union K join (fun a aC => by
    obtain ⟨x,_,ha,_⟩ := (codes a).mp aC
    exact ha.1)
  obtain ⟨Y,prod⟩ := ZF.exists_cartesianProduct Z I w Λ
  obtain ⟨F',space⟩ := ZF.fseq_space_exists_l I Z hw Y
  refine tree_from_pointwise_same_model_od_trees Z hw oΛ prod space (fun x xu => ?_)
  obtain ⟨κ,Q,F,T,oκ,p,f,od,tr,sound,hit⟩ := cover x xu
  obtain ⟨a,_,ha,least⟩ := ZF.ordinal_min_l Z φ (ρ x) oκ
    ((read x κ).mpr ⟨oκ,Q,F,T,p,f,od,tr,sound,hit⟩)
  have aC := (codes a).mpr ⟨x,xu,(read x a).mp ha,fun b ba hb => least b ba ((read x b).mpr hb)⟩
  obtain ⟨_,V,D,S,v,d,odS,tS,good,hx⟩ := (read x a).mp ha
  have sub : M.MemberSubset a Λ := fun b ba => (join b).mpr ⟨a,aC,ba⟩
  obtain ⟨tree,proj⟩ := enlarge_tree_alphabet Z hw sub v prod d space tS
  exact ⟨S,odS,tree,fun y yp => good y ((proj y).mp yp),(proj x).mpr hx⟩

include Z in
/-- With all the local trees OD in the same native model, even an
initial common alphabet bound need not be supplied. Each point
selects the least possible ordinal alphabet by unique Replacement;
their union bounds all needed alphabets. This makes the remaining
gap very precise: actual sound local trees still have to be obtained
from arbitrary HC set witnesses, with enough native definability. -/
theorem od_norms_from_unbounded_pointwise_same_model_od_trees {w U : M.Domain}
    (hw : M.IsOmega w) (odU : Od_d (M:=M) U)
    (cover : ∀ x, M.mem x U → ∃ κ Q F T : M.Domain,
      M.IsOrdinal κ ∧ M.IsCartesianProduct I Q w κ ∧ Fseq_space_d I w Q F ∧
      Od_d (M:=M) T ∧ Tree_d F T ∧
      (∀ y, Tp_projection_d I w w Q F T y → M.mem y U) ∧ Tp_projection_d I w w Q F T x) :
    ∃ η G, M.IsOrdinal η ∧ M.IsSetRelation I G ∧ Od_d (M:=M) G ∧
      (∀ x, M.mem x U ↔ ∃ h, Rd_entry_d x h G) ∧
      (∀ x h, Rd_entry_d x h G → Fn0_d w w x ∧ Fn0_d w η h) ∧
      ScaleCoordinateLimit w η U G := by
  obtain ⟨η,A,H,T,oη,pa,sp,_,od,read⟩ :=
    tree_from_unbounded_pointwise_same_model_od_trees Z hw cover
  obtain ⟨V,G,gr,god,memV,dom,typed,lim⟩ :=
    od_leftmost_norms_for_ordinal_tree Z hw oη pa sp (od odU)
  have eq : V = U := Z.1.eq_of_same_members _ _ fun x => (memV x).trans (read x).symm
  exact ⟨η,G,oη,gr,god,eq ▸ dom,typed,eq ▸ lim⟩

include Z in
/-- The actual countable norm vectors and their stabilization law from
the canonical union tree, even for a non-OD target. No supplied family
or uniform alphabet occurs in the input. This does not assert that
all norm comparisons have the low pointclass complexity of DMT 7.3. -/
theorem norm_vectors_from_unbounded_pointwise_same_model_od_trees {w U : M.Domain}
    (hw : M.IsOmega w)
    (cover : ∀ x, M.mem x U → ∃ κ Q F T : M.Domain,
      M.IsOrdinal κ ∧ M.IsCartesianProduct I Q w κ ∧ Fseq_space_d I w Q F ∧
      Od_d (M:=M) T ∧ Tree_d F T ∧
      (∀ y, Tp_projection_d I w w Q F T y → M.mem y U) ∧ Tp_projection_d I w w Q F T x) :
    ∃ θ G Y, M.IsOrdinal θ ∧ M.IsFunctionSpace I Y w θ ∧
      M.IsSetFunctionFromTo I G U Y ∧ ScaleCoordinateLimit w θ U G := by
  obtain ⟨θ,A,H,T,oθ,pa,sp,_,_,read⟩ :=
    tree_from_unbounded_pointwise_same_model_od_trees Z hw cover
  obtain ⟨V,G,Y,space,fn,memV,lim⟩ :=
    leftmost_norm_vector_function (T:=T) Z hw oθ pa sp
  have eq : V = U := Z.1.eq_of_same_members _ _ fun x => (memV x).trans (read x).symm
  exact ⟨θ,G,Y,oθ,space,eq ▸ fn,eq ▸ lim⟩

#print axioms tree_from_pointwise_same_model_od_trees
#print axioms tree_from_unbounded_pointwise_same_model_od_trees
#print axioms norm_vectors_from_unbounded_pointwise_same_model_od_trees

#print axioms od_norms_from_pointwise_same_model_od_trees
#print axioms od_norms_from_unbounded_pointwise_same_model_od_trees
end UltimateL.Intro.WeakCollapse
